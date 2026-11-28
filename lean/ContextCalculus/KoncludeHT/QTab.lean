import ContextCalculus.KoncludeHT.QModel

/-!
# SHIQ tableaux: from local conditions to a model

A `QTab` is a SHIQ tableau in the sense of Horrocks–Sattler–Tobies: a set of
elements with labels and a symmetric, hierarchy-closed edge relation such
that every label is clash-free and saturated *with respect to the tableau's
own neighbours*.  `qtab_model` builds the canonical model (transitive roles
interpreted by transitive closures) and proves the truth lemma.

The unravelling of `QModel.lean` is one way of producing a tableau; the
optimized-blocking construction of `QOpt.lean` (unravelling for Konclude's
a-blocked nodes, folding for its c-blocked nodes) is another.  Unlike
`QFinal.atMost`, the `≤` condition here counts every neighbour that does not
carry `¬C` (not only those carrying `C`), so no choose saturation is needed
at the neighbours.
-/

namespace ContextCalculus.KoncludeHT

/-- No automaton concept at top level (SHOIQ plus `Self`). -/
def XS.NoW (s : XS) : Prop :=
  match s.c with
  | .allw _ _ => False
  | _ => True

structure QTab (T : XTerm) (D : Type) where
  L : D → Finset XS
  E : D → Role → D → Prop
  /-- The element of each individual (nominal nodes of the graph). -/
  ind : Nat → D
  symm : ∀ p r q, E p r q → E q r.inverse p
  mono : ∀ p r s q, SubRole T.rias r s → E p r q → E p s q
  noW : ∀ p, ∀ s ∈ L p, s.NoW
  /-- `{i}` holds only at the element of `i`. -/
  nomPos : ∀ p i, (⟨.nom i, false⟩ : XS) ∈ L p → p = ind i
  /-- `¬{i}` never holds at the element of `i`. -/
  nomNeg : ∀ p i, (⟨.nom i, true⟩ : XS) ∈ L p → p ≠ ind i
  /-- `∃R.Self` is a loop edge. -/
  selfPos : ∀ p r, (⟨.self r, false⟩ : XS) ∈ L p → E p r p
  /-- `¬∃R.Self`: no loop edge, on a simple role (OWL's global restriction). -/
  selfNeg : ∀ p r, (⟨.self r, true⟩ : XS) ∈ L p → Simple T r ∧ ¬ E p r p
  clash : ∀ p, (∀ c, ¬ ((⟨c, false⟩ : XS) ∈ L p ∧ (⟨c, true⟩ : XS) ∈ L p)) ∧
    (⟨.bottom, false⟩ : XS) ∉ L p ∧ (⟨.top, true⟩ : XS) ∉ L p ∧
    ∀ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∉ L p
  not : ∀ p, ∀ s ∈ L p, ∀ t, s.notPart = some t → t ∈ L p
  and : ∀ p, ∀ s ∈ L p, ∀ t u, s.andParts = some (t, u) → t ∈ L p ∧ u ∈ L p
  or : ∀ p, ∀ s ∈ L p, ∀ t u, s.orParts = some (t, u) → t ∈ L p ∨ u ∈ L p
  rule : ∀ p, ∀ ρ ∈ T.rules, ρ.PosTrig → (∀ t ∈ ρ.trig, t ∈ L p) → ρ.cons ∈ L p
  domain : ∀ p, ∀ δ ∈ T.domains, ∀ q, E p δ.role q → δ.cons ∈ L p
  all : ∀ p, ∀ s ∈ L p, ∀ S f, s.allFiller = some (S, f) → ∀ q, E p S q → f ∈ L q
  allTrans : ∀ p, ∀ s ∈ L p, ∀ S f, s.allFiller = some (S, f) → ∀ R : Role, R.name ∈ T.trans →
    SubRole T.rias R S → ∀ q, E p R q → s.retarget R ∈ L q
  ex : ∀ p, ∀ s ∈ L p, ∀ r f, s.exFiller = some (r, f) → ∃ q, E p r q ∧ f ∈ L q
  atLeast : ∀ p, ∀ s ∈ L p, ∀ n r f, s.atLeastPart = some (n, r, f) →
    ∃ l : List D, l.Nodup ∧ l.length = n ∧ ∀ q ∈ l, E p r q ∧ f ∈ L q
  atMost : ∀ p, ∀ s ∈ L p, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r ∧
    ∀ l : List D, l.Nodup → (∀ q ∈ l, E p r q ∧ (⟨c, true⟩ : XS) ∉ L q) → l.length ≤ n

/-- Every atom of the concept satisfies `P`. -/
def XC.AllAtoms (P : Nat → Prop) : XC → Prop
  | .atom a => P a
  | .not c => c.AllAtoms P
  | .and c d => c.AllAtoms P ∧ d.AllAtoms P
  | .or c d => c.AllAtoms P ∧ d.AllAtoms P
  | .some _ c => c.AllAtoms P
  | .all _ c => c.AllAtoms P
  | .atLeast _ _ c => c.AllAtoms P
  | .atMost _ _ c => c.AllAtoms P
  | .allw _ c => c.AllAtoms P
  | _ => True

theorem XC.allAtoms_of {P : Nat → Prop} (h : ∀ a, P a) : ∀ c : XC, c.AllAtoms P := by
  intro c; induction c <;> simp_all [XC.AllAtoms]

namespace QTab

variable {T : XTerm} {D : Type} (U : QTab T D)

def TC (p : D) (r : Role) (q : D) : Prop :=
  U.E p r q ∨ ∃ R : Role, R.name ∈ T.trans ∧ SubRole T.rias R r ∧
    Relation.TransGen (fun u v => U.E u R v) p q

theorem TC.mono {p q : D} {r s : Role} (hrs : SubRole T.rias r s) (h : U.TC p r q) : U.TC p s q := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (U.mono _ _ _ _ hrs h)
  · exact Or.inr ⟨R, hR, hsub.trans hrs, ht⟩

theorem TC.swap {p q : D} {r : Role} (h : U.TC q r p) : U.TC p r.inverse q := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (U.symm _ _ _ h)
  · refine Or.inr ⟨R.inverse, by simpa using hR, hsub.inverse, ?_⟩
    clear hsub hR
    induction ht with
    | single h => exact .single (U.symm _ _ _ h)
    | tail _ h ih => exact Relation.TransGen.head (U.symm _ _ _ h) ih

def interp (p₀ : D) : XInterp D where
  atom a p := (⟨.atom a, false⟩ : XS) ∈ U.L p
  role n p q := U.TC p ⟨n, false⟩ q
  ind := U.ind

theorem interp_rel {p₀ : D} (r : Role) (p q : D) : (U.interp p₀).rel r p q ↔ U.TC p r q := by
  rcases r with ⟨n, b⟩
  cases b
  · simp [XInterp.rel, XInterp.toInterp, Interp.rel, interp]
  · simp only [XInterp.rel, XInterp.toInterp, Interp.rel, interp, if_true]
    constructor
    · intro h; simpa [Role.inverse] using TC.swap U h
    · intro h; simpa [Role.inverse] using TC.swap U h

theorem interp_trans {p₀ : D} {n : Nat} (hn : n ∈ T.trans) : (U.interp p₀).TransRole n := by
  intro x y z h1 h2
  have toT : ∀ {u v : D}, U.TC u ⟨n, false⟩ v →
      Relation.TransGen (fun u v => U.E u ⟨n, false⟩ v) u v := by
    intro u v h
    rcases h with h | ⟨R, _, hsub, ht⟩
    · exact .single h
    · exact Relation.TransGen.mono (fun a b h => U.mono _ _ _ _ hsub h) ht
  exact Or.inr ⟨⟨n, false⟩, hn, .refl _, (toT h1).trans (toT h2)⟩

theorem all_canon (p q : D) {s f : XS} {S : Role} (hs : s ∈ U.L p)
    (hf : s.allFiller = some (S, f)) (h : U.TC p S q) : f ∈ U.L q := by
  rcases h with h | ⟨R, htr, hRS, ht⟩
  · exact U.all p s hs S f hf q h
  · have key : ∀ v, Relation.TransGen (fun u v => U.E u R v) p v →
        s.retarget R ∈ U.L v ∧ f ∈ U.L v := by
      intro v hv
      induction hv with
      | single h =>
          exact ⟨U.allTrans p s hs S f hf R htr hRS _ h,
            U.all p s hs S f hf _ (U.mono _ _ _ _ hRS h)⟩
      | tail _ h ih =>
          rename_i b c _
          have hf' := XS.allFiller_retarget hf R
          refine ⟨?_, U.all b _ ih.1 R f hf' c h⟩
          have h2 := U.allTrans b _ ih.1 R f hf' R htr (.refl _) c h
          rwa [XS.retarget_retarget hf] at h2
    exact (key q ht).2

/-- An interpretation agrees with the labels on atom `a`. -/
def Resp (J : XInterp D) (a : Nat) : Prop :=
  ∀ p, ((⟨.atom a, false⟩ : XS) ∈ U.L p → J.atom a p) ∧
    ((⟨.atom a, true⟩ : XS) ∈ U.L p → ¬ J.atom a p)

/-- **Truth lemma, general form.**  Any interpretation with the canonical
roles and individuals satisfies the labels on every concept whose atoms it
interprets in agreement with the labels (`Resp`).  Atoms outside the labels
are free: this is what lazy unfolding of definitions needs. -/
theorem truthJ (J : XInterp D) (hJ : ∀ r p q, J.rel r p q ↔ U.TC p r q)
    (hind : ∀ i, J.ind i = U.ind i) (c : XC) (hc : c.AllAtoms (U.Resp J)) : ∀ p : D,
    ((⟨c, false⟩ : XS) ∈ U.L p → J.sat c p) ∧
    ((⟨c, true⟩ : XS) ∈ U.L p → ¬ J.sat c p) := by
  have shq : ∀ (p : D) {b : Bool} {c : XC}, (⟨c, b⟩ : XS) ∈ U.L p → XS.NoW ⟨c, b⟩ :=
    fun p _ _ h => U.noW p _ h
  -- the `≤` bound in the model
  have bound : ∀ (p : D) {s : XS} (hs : s ∈ U.L p) {n : Nat} {r : Role} {c : XC}
      (hp : s.atMostPart = some (n, r, c))
      (ihc : ∀ q, (⟨c, true⟩ : XS) ∈ U.L q → ¬ J.sat c q)
      (l : List D), l.Nodup → (∀ q ∈ l, J.rel r p q ∧ J.sat c q) →
        l.length ≤ n := by
    intro p s hs n r c hp ihc l hl hall
    obtain ⟨hsimp, hb⟩ := U.atMost p s hs n r c hp
    apply hb l hl
    intro q hq
    obtain ⟨hrel, hsat⟩ := hall q hq
    rcases (hJ r p q).1 hrel with hu | ⟨R, htr, hRr, _⟩
    · exact ⟨hu, fun h => ihc q h hsat⟩
    · exact absurd hRr (hsimp R htr)
  induction c with
  | top => intro p; exact ⟨fun _ => trivial, fun h _ => (U.clash p).2.2.1 h⟩
  | bottom => intro p; exact ⟨fun h => (U.clash p).2.1 h, fun _ h => h⟩
  | atom a => intro p; exact ⟨fun h => (hc p).1 h, fun h => (hc p).2 h⟩
  | nom i =>
      intro p
      exact ⟨fun h => (U.nomPos p i h).trans (hind i).symm,
        fun h e => U.nomNeg p i h (e.trans (hind i))⟩
  | self r =>
      intro p
      constructor
      · intro h; exact (hJ r p p).2 (Or.inl (U.selfPos p r h))
      · intro h hs
        obtain ⟨hsimp, hne⟩ := U.selfNeg p r h
        rcases (hJ r p p).1 hs with he | ⟨R, htr, hRr, _⟩
        · exact hne he
        · exact hsimp R htr hRr
  | allw w c _ => intro p; exact ⟨fun h => absurd (shq p h) id, fun h => absurd (shq p h) id⟩
  | not c ih =>
      intro p
      constructor
      · intro h hs; exact (ih hc p).2 (U.not p _ h ⟨c, true⟩ rfl) hs
      · intro h hs; exact hs ((ih hc p).1 (U.not p _ h ⟨c, false⟩ rfl))
  | and c d ihc ihd =>
      intro p
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := U.and p _ h ⟨c, false⟩ ⟨d, false⟩ rfl
        exact ⟨(ihc hc.1 p).1 h1, (ihd hc.2 p).1 h2⟩
      · intro h hs
        rcases U.or p _ h ⟨c, true⟩ ⟨d, true⟩ rfl with h1 | h1
        · exact (ihc hc.1 p).2 h1 hs.1
        · exact (ihd hc.2 p).2 h1 hs.2
  | or c d ihc ihd =>
      intro p
      constructor
      · intro h
        rcases U.or p _ h ⟨c, false⟩ ⟨d, false⟩ rfl with h1 | h1
        · exact Or.inl ((ihc hc.1 p).1 h1)
        · exact Or.inr ((ihd hc.2 p).1 h1)
      · intro h hs
        obtain ⟨h1, h2⟩ := U.and p _ h ⟨c, true⟩ ⟨d, true⟩ rfl
        rcases hs with hs | hs
        · exact (ihc hc.1 p).2 h1 hs
        · exact (ihd hc.2 p).2 h2 hs
  | some r c ih =>
      intro p
      constructor
      · intro h
        obtain ⟨q, hq, hfq⟩ := U.ex p _ h r ⟨c, false⟩ rfl
        exact ⟨q, (hJ r p q).2 (Or.inl hq), (ih hc q).1 hfq⟩
      · rintro h ⟨q, hrel, hq⟩
        exact (ih hc q).2 (U.all_canon p q h (f := ⟨c, true⟩) (S := r) rfl
          ((hJ r p q).1 hrel)) hq
  | all r c ih =>
      intro p
      constructor
      · intro h q hrel
        exact (ih hc q).1 (U.all_canon p q h (f := ⟨c, false⟩) (S := r) rfl
          ((hJ r p q).1 hrel))
      · intro h hall
        obtain ⟨q, hq, hfq⟩ := U.ex p _ h r ⟨c, true⟩ rfl
        exact (ih hc q).2 hfq (hall q ((hJ r p q).2 (Or.inl hq)))
  | atLeast n r c ih =>
      intro p
      constructor
      · intro h
        obtain ⟨l, hl, hll, hallq⟩ := U.atLeast p _ h n r ⟨c, false⟩ rfl
        exact ⟨l, hl, hll, fun q hq => ⟨(hJ r p q).2 (Or.inl (hallq q hq).1),
          (ih hc q).1 (hallq q hq).2⟩⟩
      · intro h hs
        cases n with
        | zero => exact (U.clash p).2.2.2 r c h
        | succ m =>
            obtain ⟨l, hl, hll, hallq⟩ := hs
            have := bound p h (n := m) (r := r) (c := c) rfl (fun q => (ih hc q).2) l hl hallq
            omega
  | atMost n r c ih =>
      intro p
      constructor
      · intro h l hl hallq
        exact bound p h (n := n) (r := r) (c := c) rfl (fun q => (ih hc q).2) l hl hallq
      · intro h hs
        obtain ⟨l, hl, hll, hallq⟩ := U.atLeast p _ h (n + 1) r ⟨c, false⟩ rfl
        have := hs l hl (fun q hq => ⟨(hJ r p q).2 (Or.inl (hallq q hq).1),
          (ih hc q).1 (hallq q hq).2⟩)
        omega

/-- **Truth lemma for SHIQ tableaux.** -/
theorem truth (p₀ : D) (c : XC) : ∀ p : D,
    ((⟨c, false⟩ : XS) ∈ U.L p → (U.interp p₀).sat c p) ∧
    ((⟨c, true⟩ : XS) ∈ U.L p → ¬ (U.interp p₀).sat c p) :=
  U.truthJ _ (fun r p q => U.interp_rel r p q) (fun _ => rfl) c
    (XC.allAtoms_of (fun a p => ⟨fun h => h, fun h h' => (U.clash p).1 _ ⟨h', h⟩⟩) c)

theorem truthS (p₀ p : D) {s : XS} (hs : s ∈ U.L p) : (U.interp p₀).satS s p := by
  rcases s with ⟨c, b⟩
  cases b
  · simpa using (U.truth p₀ c p).1 hs
  · simpa using (U.truth p₀ c p).2 hs

theorem modelsPosTerm (hch : T.chains = []) (p₀ : D) : (U.interp p₀).modelsPosTerm T := by
  refine ⟨?_, ?_, ?_, fun n hn => U.interp_trans hn, by simp [hch]⟩
  · intro ρ hρ hpos p htrig
    apply U.truthS p₀ p
    apply U.rule p ρ hρ hpos
    intro t ht
    obtain ⟨a, rfl⟩ := hpos t ht
    simpa [interp, XInterp.sat] using htrig _ ht
  · intro δ hδ p q hrel
    apply U.truthS p₀ p
    rcases (U.interp_rel _ p q).1 hrel with h | ⟨R, _, hRS, ht⟩
    · exact U.domain p δ hδ q h
    · obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.1 ht
      exact U.domain p δ hδ b (U.mono _ _ _ _ hRS hb)
  · intro a ha p q hrel
    rw [interp_rel] at hrel ⊢
    exact TC.mono U (.step (.refl _) (Or.inl ha)) hrel

end QTab

/-- **Model existence from a SHIQ tableau.** -/
theorem qtab_model {T : XTerm} {D : Type} (U : QTab T D) {O : XTBox} (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O) (p : D) :
    ∃ I : XInterp D, I.modelsTBox O ∧ (∀ s ∈ U.L p, I.satS s p) ∧
      ∀ a, I.sat (.atom a) p ↔ (⟨.atom a, false⟩ : XS) ∈ U.L p :=
  ⟨U.interp p, hcomp _ _ (U.modelsPosTerm hch p), fun _ hs => U.truthS p p hs, fun _ => Iff.rfl⟩

/-- **Model existence from a SHOIQ tableau with an ABox.**  When the
elements of the individuals carry their asserted types, are linked by their
asserted roles and are distinct for `different` assertions, the canonical
model satisfies TBox and ABox, and every label. -/
theorem qtab_abox_model {T : XTerm} {D : Type} (U : QTab T D) {O : XTBox} {A : XABox}
    (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (htypes : ∀ p ∈ A.types, (⟨p.2, false⟩ : XS) ∈ U.L (U.ind p.1))
    (hroles : ∀ p ∈ A.roles, U.E (U.ind p.2.1) p.1 (U.ind p.2.2))
    (hdiff : ∀ p ∈ A.diff, U.ind p.1 ≠ U.ind p.2) (p₀ : D) :
    (U.interp p₀).modelsTBox O ∧ (U.interp p₀).modelsABox A ∧
      (∀ p, ∀ s ∈ U.L p, (U.interp p₀).satS s p) := by
  refine ⟨hcomp _ _ (U.modelsPosTerm hch p₀), ⟨?_, ?_, ?_⟩, fun p _ hs => U.truthS p₀ p hs⟩
  · intro p hp; simpa using U.truthS p₀ _ (htypes p hp)
  · intro p hp; exact (U.interp_rel _ _ _).2 (Or.inl (hroles p hp))
  · intro p hp; exact hdiff p hp

end ContextCalculus.KoncludeHT
