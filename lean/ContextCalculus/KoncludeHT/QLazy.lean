import ContextCalculus.KoncludeHT.QTab

/-!
# Lazy unfolding of `CCEQ` definitions and the partial-equivalence read-off

The bridge encodes a definition `A ≡ D` of a *host* `A` (a name with a
single equivalence, not otherwise told, whose definition does not reach it)
by lazy unfolding only: `A → D` and `¬A → ¬D`, no rule from `D` back to `A`
(`add_equivalent_definition`, `CCEQ`).  A finished graph can then satisfy
`D` at a node whose label has neither `A` nor `¬A`, so the canonical model
need not satisfy `D ⊑ A`, and the absence of `A` from the root label says
nothing.  The port therefore refutes a candidate host `A` only through its
*partial-equivalence marker* `M`: fresh, with absorbed rules `Pᵢ → M` for the
triggerable conjuncts `Pᵢ` of `D` (`eq_candidate_markers`,
`bridge_model_refutes_candidate`).

* `lazy_model` — every tableau (`QTab`) whose labels are closed under both
  unfoldings has a model of the source TBox (including `D ⊑ A`) that
  satisfies every label: hosts are reinterpreted by their definitions, by
  recursion on an acyclicity rank.  Needed: the hosts occur in the trigger of
  no rule other than their own unfolding.
* `cceq_refutes` — if moreover `M` is not in the label of `p`, that model
  makes `A` false at `p`; so a candidate host whose marker is absent from a
  finished clash-free root is not a subsumer.
-/

namespace ContextCalculus.KoncludeHT

theorem XC.AllAtoms.mono {P Q : Nat → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {c : XC}, c.AllAtoms P → c.AllAtoms Q := by
  intro c
  induction c <;> simp_all [XC.AllAtoms]

theorem wordRel_congr {D : Type} (role : Nat → D → D → Prop) (ind : Nat → D)
    (A A' : Nat → D → Prop) : ∀ w : List Role,
      (⟨A, role, ind⟩ : XInterp D).wordRel w = (⟨A', role, ind⟩ : XInterp D).wordRel w := by
  intro w
  induction w with
  | nil => rfl
  | cons r w ih => funext x y; simp only [XInterp.wordRel, ih]; rfl

/-- Interpretations differing only on atoms outside a concept agree on it. -/
theorem sat_congr {D : Type} (role : Nat → D → D → Prop) (ind : Nat → D)
    (A A' : Nat → D → Prop) {P : Nat → Prop} (hA : ∀ a, P a → A a = A' a) :
    ∀ c : XC, c.AllAtoms P →
      (⟨A, role, ind⟩ : XInterp D).sat c = (⟨A', role, ind⟩ : XInterp D).sat c := by
  intro c hc
  induction c with
  | atom a => funext x; simp [XInterp.sat, hA a hc]
  | not c ih => funext x; simp [XInterp.sat, ih hc]
  | and c d ihc ihd => funext x; simp [XInterp.sat, ihc hc.1, ihd hc.2]
  | or c d ihc ihd => funext x; simp [XInterp.sat, ihc hc.1, ihd hc.2]
  | some r c ih => funext x; simp only [XInterp.sat, ih hc]; rfl
  | all r c ih => funext x; simp only [XInterp.sat, ih hc]; rfl
  | atLeast n r c ih => funext x; simp only [XInterp.sat, ih hc]; rfl
  | atMost n r c ih => funext x; simp only [XInterp.sat, ih hc]; rfl
  | allw w c ih => funext x; simp only [XInterp.sat, ih hc, wordRel_congr role ind A A']
  | top => rfl
  | bottom => rfl
  | nom i => rfl
  | self r => rfl

/-- Lazily unfolded definitions: host predicate, definitions, a rank that
decreases from a host to the hosts of its definition, and a bound on the
ranks of hosts. -/
structure LazyDefs where
  isH : Nat → Prop
  dfn : Nat → XC
  rk : Nat → Nat
  bound : Nat
  rk_lt : ∀ a, isH a → rk a < bound
  acyc : ∀ a, isH a → (dfn a).AllAtoms (fun b => isH b → rk b < rk a)

namespace QTab

variable {T : XTerm} {D : Type} (U : QTab T D) (Z : LazyDefs)

open Classical in
/-- Atoms after reinterpreting the hosts of rank `< n` by their definitions. -/
noncomputable def lzA (p₀ : D) : Nat → Nat → D → Prop
  | 0 => fun a x => (⟨.atom a, false⟩ : XS) ∈ U.L x
  | n + 1 => fun a x =>
      if Z.isH a ∧ Z.rk a = n then
        (⟨lzA p₀ n, (U.interp p₀).role, U.ind⟩ : XInterp D).sat (Z.dfn a) x
      else lzA p₀ n a x

def lzI (p₀ : D) (n : Nat) : XInterp D := ⟨U.lzA Z p₀ n, (U.interp p₀).role, U.ind⟩

theorem lzA_nonhost (p₀ : D) {a : Nat} (ha : ¬ Z.isH a) :
    ∀ n, U.lzA Z p₀ n a = fun x => (⟨.atom a, false⟩ : XS) ∈ U.L x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      simp only [lzA, ha, false_and, if_false]
      rw [ih]

theorem lzA_stable (p₀ : D) {a : Nat} (ha : Z.isH a) :
    ∀ n, Z.rk a < n → U.lzA Z p₀ n a = U.lzA Z p₀ (Z.rk a + 1) a := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : Z.rk a = n
      · subst h; rfl
      · have h2 : U.lzA Z p₀ (n + 1) a = U.lzA Z p₀ n a := by
          funext x; simp only [lzA, h, and_false, if_false]
        rw [h2, ih (by omega)]

/-- The model of the lazily unfolded definitions. -/
noncomputable def lzJ (p₀ : D) : XInterp D := U.lzI Z p₀ Z.bound

/-- In the model, every host is equivalent to its definition. -/
theorem lzJ_def (p₀ : D) {a : Nat} (ha : Z.isH a) (x : D) :
    (U.lzJ Z p₀).sat (Z.dfn a) x ↔ (U.lzJ Z p₀).atom a x := by
  have hstab := U.lzA_stable Z p₀ ha Z.bound (Z.rk_lt a ha)
  have e1 : (U.lzJ Z p₀).atom a x =
      (⟨U.lzA Z p₀ (Z.rk a), (U.interp p₀).role, U.ind⟩ : XInterp D).sat (Z.dfn a) x := by
    show U.lzA Z p₀ Z.bound a x = _
    rw [hstab]; simp [lzA, ha]
  rw [e1]
  have := sat_congr (U.interp p₀).role U.ind (U.lzA Z p₀ Z.bound) (U.lzA Z p₀ (Z.rk a))
    (P := fun b => Z.isH b → Z.rk b < Z.rk a) (fun b hb => by
      by_cases hbh : Z.isH b
      · have h1 := hb hbh
        rw [U.lzA_stable Z p₀ hbh _ (Z.rk_lt b hbh), U.lzA_stable Z p₀ hbh _ h1]
      · rw [U.lzA_nonhost Z p₀ hbh, U.lzA_nonhost Z p₀ hbh]) (Z.dfn a) (Z.acyc a ha)
  show (U.lzI Z p₀ Z.bound).sat (Z.dfn a) x ↔ _
  unfold lzI
  rw [this]

theorem lzJ_rel (p₀ : D) (r : Role) (p q : D) : (U.lzJ Z p₀).rel r p q ↔ U.TC p r q :=
  U.interp_rel (p₀ := p₀) r p q

/-- The labels are closed under both unfoldings of every host. -/
def Unfolds : Prop :=
  ∀ a, Z.isH a → ∀ p, ((⟨.atom a, false⟩ : XS) ∈ U.L p → (⟨Z.dfn a, false⟩ : XS) ∈ U.L p) ∧
    ((⟨.atom a, true⟩ : XS) ∈ U.L p → (⟨Z.dfn a, true⟩ : XS) ∈ U.L p)

theorem lzJ_resp (p₀ : D) (hU : U.Unfolds Z) : ∀ a, U.Resp (U.lzJ Z p₀) a := by
  have key : ∀ n a, Z.rk a < n → U.Resp (U.lzJ Z p₀) a := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
        intro a _
        by_cases ha : Z.isH a
        · have hc : (Z.dfn a).AllAtoms (U.Resp (U.lzJ Z p₀)) := by
            apply XC.AllAtoms.mono _ (Z.acyc a ha)
            intro b hb
            by_cases hbh : Z.isH b
            · exact ih b (by have := hb hbh; omega)
            · intro p
              have e : (U.lzJ Z p₀).atom b p ↔ (⟨.atom b, false⟩ : XS) ∈ U.L p := by
                show U.lzA Z p₀ Z.bound b p ↔ _
                rw [U.lzA_nonhost Z p₀ hbh]
              exact ⟨fun h => e.2 h, fun h h' => (U.clash p).1 _ ⟨e.1 h', h⟩⟩
          have tr := U.truthJ (U.lzJ Z p₀) (U.lzJ_rel Z p₀) (fun _ => rfl) (Z.dfn a) hc
          intro p
          refine ⟨fun h => (U.lzJ_def Z p₀ ha p).1 ((tr p).1 ((hU a ha p).1 h)),
            fun h h' => (tr p).2 ((hU a ha p).2 h) ((U.lzJ_def Z p₀ ha p).2 h')⟩
        · intro p
          have e : (U.lzJ Z p₀).atom a p ↔ (⟨.atom a, false⟩ : XS) ∈ U.L p := by
            show U.lzA Z p₀ Z.bound a p ↔ _
            rw [U.lzA_nonhost Z p₀ ha]
          exact ⟨fun h => e.2 h, fun h h' => (U.clash p).1 _ ⟨e.1 h', h⟩⟩
  exact fun a => key (Z.rk a + 1) a (by omega)

theorem lzJ_truthS (p₀ : D) (hU : U.Unfolds Z) (p : D) {s : XS} (hs : s ∈ U.L p) :
    (U.lzJ Z p₀).satS s p := by
  rcases s with ⟨c, b⟩
  have tr := U.truthJ (U.lzJ Z p₀) (U.lzJ_rel Z p₀) (fun _ => rfl) c
    (XC.allAtoms_of (U.lzJ_resp Z p₀ hU) c)
  cases b
  · simpa using (tr p).1 hs
  · simpa using (tr p).2 hs

/-- Hosts occur in the trigger of no rule except their own unfolding. -/
def HostFree (T : XTerm) (Z : LazyDefs) : Prop :=
  ∀ ρ ∈ T.rules, ρ.PosTrig →
    (∀ t ∈ ρ.trig, ∀ a, t = (⟨.atom a, false⟩ : XS) → ¬ Z.isH a) ∨
    (∃ a, Z.isH a ∧ ρ.trig = [⟨.atom a, false⟩] ∧ ρ.cons = ⟨Z.dfn a, false⟩)

theorem lzJ_modelsPosTerm (hch : T.chains = []) (p₀ : D) (hU : U.Unfolds Z)
    (hfree : HostFree T Z) : (U.lzJ Z p₀).modelsPosTerm T := by
  obtain ⟨-, -, hrias, htrans, -⟩ := U.modelsPosTerm hch p₀
  refine ⟨?_, ?_, hrias, htrans, by simp [hch]⟩
  · intro ρ hρ hpos p htrig
    rcases hfree ρ hρ hpos with hnh | ⟨a, ha, htr, hcons⟩
    · apply U.lzJ_truthS Z p₀ hU p
      apply U.rule p ρ hρ hpos
      intro t ht
      obtain ⟨a, rfl⟩ := hpos t ht
      have h := htrig _ ht
      have hna := hnh _ ht a rfl
      simp only [XInterp.satS_pos, XInterp.sat] at h
      have : U.lzA Z p₀ Z.bound a p := h
      rwa [U.lzA_nonhost Z p₀ hna] at this
    · rw [hcons]
      have h := htrig ⟨.atom a, false⟩ (by rw [htr]; simp)
      simp only [XInterp.satS_pos, XInterp.sat] at h ⊢
      exact (U.lzJ_def Z p₀ ha p).2 h
  · intro δ hδ p q hrel
    apply U.lzJ_truthS Z p₀ hU p
    rcases (U.lzJ_rel Z p₀ _ p q).1 hrel with h | ⟨R, _, hRS, ht⟩
    · exact U.domain p δ hδ q h
    · obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.1 ht
      exact U.domain p δ hδ b (U.mono _ _ _ _ hRS hb)

end QTab

/-- **Lazy unfolding is complete.**  If the encoding axiomatises the source
TBox once the reverse inclusions `D ⊑ A` of the hosts are added, a tableau
closed under both unfoldings has a model of the source TBox satisfying
every label, in which non-host atoms are read off the labels. -/
theorem lazy_model {T : XTerm} {D : Type} (U : QTab T D) (Z : LazyDefs) {O : XTBox}
    (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T →
      (∀ a, Z.isH a → ∀ x, I.sat (Z.dfn a) x → I.atom a x) → I.modelsTBox O)
    (hU : U.Unfolds Z) (hfree : QTab.HostFree T Z) (p₀ : D) :
    ∃ I : XInterp D, I.modelsTBox O ∧ (∀ p, ∀ s ∈ U.L p, I.satS s p) ∧
      (∀ a, ¬ Z.isH a → ∀ p, I.atom a p ↔ (⟨.atom a, false⟩ : XS) ∈ U.L p) ∧
      (∀ a, Z.isH a → ∀ p, I.atom a p ↔ I.sat (Z.dfn a) p) ∧
      I.modelsPosTerm T := by
  refine ⟨U.lzJ Z p₀, hcomp _ _ (U.lzJ_modelsPosTerm Z hch p₀ hU hfree)
    (fun a ha x h => (U.lzJ_def Z p₀ ha x).1 h), fun p s hs => U.lzJ_truthS Z p₀ hU p hs,
    fun a ha p => ?_, fun a ha p => (U.lzJ_def Z p₀ ha p).symm,
    U.lzJ_modelsPosTerm Z hch p₀ hU hfree⟩
  show U.lzA Z p₀ Z.bound a p ↔ _
  rw [U.lzA_nonhost Z p₀ ha]

/-- **The partial-equivalence read-off is correct.**  Let host `h` have a
marker `m` (not a host) such that every model of the encoding satisfies
`P ⊑ m` for each listed part `P`, and every instance of `h`'s definition
satisfies some listed part (e.g. the parts are conjuncts of the definition
and the list is nonempty).  If `m` is absent from the label of `p`, there is
a model of the source TBox satisfying the label of `p` in which `h` is false
at `p`: the candidate `h` is refuted. -/
theorem cceq_refutes {T : XTerm} {D : Type} (U : QTab T D) (Z : LazyDefs) {O : XTBox}
    (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T →
      (∀ a, Z.isH a → ∀ x, I.sat (Z.dfn a) x → I.atom a x) → I.modelsTBox O)
    (hU : U.Unfolds Z) (hfree : QTab.HostFree T Z)
    {h m : Nat} (hh : Z.isH h) (hm : ¬ Z.isH m) (parts : List XC)
    (hparts : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → ∀ P ∈ parts, ∀ x,
      I.sat P x → I.atom m x)
    (hdef : ∀ (D : Type) (I : XInterp D) (x : D), I.sat (Z.dfn h) x → ∃ P ∈ parts, I.sat P x)
    (p : D) (hmp : (⟨.atom m, false⟩ : XS) ∉ U.L p) :
    ∃ I : XInterp D, I.modelsTBox O ∧ (∀ s ∈ U.L p, I.satS s p) ∧ ¬ I.atom h p := by
  obtain ⟨I, hO, hL, hnh, hhost, hpos⟩ := lazy_model U Z hch hcomp hU hfree p
  refine ⟨I, hO, hL p, fun hI => hmp ?_⟩
  obtain ⟨P, hP, hPx⟩ := hdef D I p ((hhost h hh p).1 hI)
  exact (hnh m hm p).1 (hparts D I hpos P hP p hPx)

end ContextCalculus.KoncludeHT
