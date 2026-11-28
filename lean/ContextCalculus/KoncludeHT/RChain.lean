import ContextCalculus.KoncludeHT.QChain
import ContextCalculus.KoncludeHT.NRExact

/-!
# Regular role chains through automaton states (SROIQ + Self)

Konclude handles a universal `∀R.C` over a role `R` that complex role
inclusions reach by its role automaton (`CRoleChainAutomataTransformation
PreProcess`, port `preprocess/role_chain_automata.rs`): the concept turns into
a fresh trigger (`CCAQCHOOCE`), each automaton state is a *fresh concept*
(`CCAQAND`), and each transition `q -r-> q'` is a concept `∀r.q'` in the
state (`CCAQALL`); the final state carries `C`.  The tableau's plain
`∀`-rule then propagates the states along edges; complex roles never reach
the plain `∀`-rule with their own name.

The Lean model does the same: the automaton states are fresh atoms
`X(k, q)` (`fa base k (q + 1)`) of a translated TBox `chElim`, with

* `Y(k) ⊑ X(k, q₀)` — the trigger starts the automaton of entry `k`
  (the `k`-th complex `∀R.C` of the input, `Y(k)` replaces it),
* `X(k, q) ⊑ ∀r.X(k, q')` for every transition `(q, r, q')`,
* `X(k, f) ⊑ C` for every final state `f`,
* `¬Y(k) ⊑ ∃R.¬C` — the negative side (`CCAQSOME`: the generating concept
  of `¬∀R.C`).

`∃R.C` over a complex role is `¬∀R.¬C`.  The role chains are dropped from
the translated TBox; the role hierarchy and transitivity stay.  So the
`∀`-propagation along automaton transitions is the terminology rule plus the
`∀` rule of both search relations, all automaton states are atoms of the
closure, and the SHOIQ + Self results apply to the translated TBox.

Conditions on the automata (`RegAut`, Horrocks–Kutz–Sattler's regular
RBoxes, stated as closure properties of the automaton rather than through
the construction): every complex role has an automaton that reads the role
itself into a final state, is closed under the role hierarchy, under
transitivity (a transition over a transitive role splits in two) and under
the chains (a transition over the super-role of a chain is a run reading the
chain), and is sound (every run is a path of the role in every model of the
RBox).  Chains are closed under inversion.  Cardinality restrictions and
`Self` are on roles no chain reaches (OWL's simple roles).

Main results:

* `chElim_sound`, `chElim_complete`: a model of TBox (with chains) and ABox
  gives a model of the translated TBox and ABox with the same names, and
  conversely (roles reinterpreted by the least relation closed under
  hierarchy, transitivity and chains);
* `owl_rchain_exact`: the restricted search on the translated input
  terminates, ends closed or complete, and closes exactly when the OWL
  translation of the input *with its role chains* is inconsistent;
* `owl_rchain_subsumption`, `owl_rchain_classify`: the same for subsumption
  with respect to TBox and ABox, and for every pair of class names.
-/

namespace ContextCalculus.KoncludeHT

/-- A role automaton: initial state, transitions labelled by roles, final
states. -/
structure Aut where
  init : Nat
  delta : List (Nat × Role × Nat)
  fin : List Nat
deriving DecidableEq, Repr

/-- Runs of an automaton through an interpretation: from state `q` at `x`
along role edges to a final state at `y`. -/
inductive XInterp.Run {D : Type} (I : XInterp D) (A : Aut) : Nat → D → D → Prop
  | fin {q : Nat} {x : D} : q ∈ A.fin → XInterp.Run I A q x x
  | step {q q' : Nat} {r : Role} {x z y : D} : (q, r, q') ∈ A.delta → I.rel r x z →
      XInterp.Run I A q' z y → XInterp.Run I A q x y

/-- The automaton reads the word `w` from `q` to `q'`. -/
def Aut.Word (A : Aut) : Nat → List Role → Nat → Prop
  | q, [], q' => q = q'
  | q, r :: w, q' => ∃ m, (q, r, m) ∈ A.delta ∧ A.Word m w q'

/-- No chain reaches the role. -/
def ChainFree (O : XTBox) (r : Role) : Prop := ∀ ch ∈ O.chains, ¬ SubRole O.rias ch.sup r

/-- The interpretation satisfies the RBox of `O`. -/
def XInterp.RBox {D : Type} (I : XInterp D) (O : XTBox) : Prop :=
  (∀ a ∈ O.rias, I.modelsRIA a) ∧ (∀ n ∈ O.trans, I.TransRole n) ∧
    (∀ ch ∈ O.chains, I.modelsChain ch)

/-- Regular role automata for the RBox of `O`: `aut r` is the automaton of
the complex role `r`. -/
structure RegAut (O : XTBox) (aut : Role → Option Aut) : Prop where
  inv : ∀ ch ∈ O.chains, ch.inv ∈ O.chains
  none : ∀ r, aut r = none → ChainFree O r
  start : ∀ r A, aut r = some A → ∃ f ∈ A.fin, (A.init, r, f) ∈ A.delta
  sub : ∀ r A, aut r = some A → ∀ q s q', (q, s, q') ∈ A.delta → ∀ s', SubRole O.rias s' s →
    (q, s', q') ∈ A.delta
  trans : ∀ r A, aut r = some A → ∀ q s q', (q, s, q') ∈ A.delta → s.name ∈ O.trans →
    ∃ m, (q, s, m) ∈ A.delta ∧ (m, s, q') ∈ A.delta
  chain : ∀ r A, aut r = some A → ∀ q q', ∀ ch ∈ O.chains, (q, ch.sup, q') ∈ A.delta →
    A.Word q ch.word q'
  sound : ∀ r A, aut r = some A → ∀ (D : Type) (I : XInterp D), I.RBox O → ∀ x y,
    I.Run A A.init x y → I.rel r x y

/-! ## The least role relation closed under the RBox -/

section Closure

variable {D : Type} (O : XTBox) (B : Role → D → D → Prop)

structure RClosed (X : Role → D → D → Prop) : Prop where
  base : ∀ r x y, B r x y → X r x y
  sub : ∀ r s x y, X r x y → SubRole O.rias r s → X s x y
  trans : ∀ r x y z, r.name ∈ O.trans → X r x y → X r y z → X r x z
  chain : ∀ ch ∈ O.chains, ∀ x y, WordR X ch.word x y → X ch.sup x y

/-- The least relation containing `B` and closed under hierarchy,
transitivity and chains. -/
def RCl (r : Role) (x y : D) : Prop := ∀ X, RClosed O B X → X r x y

theorem rcl_closed : RClosed O B (RCl O B) where
  base r x y h X hX := hX.base r x y h
  sub r s x y h hrs X hX := hX.sub r s x y (h X hX) hrs
  trans r x y z ht h1 h2 X hX := hX.trans r x y z ht (h1 X hX) (h2 X hX)
  chain ch hch x y hw X hX := hX.chain ch hch x y (WordR.mono (fun _ _ _ h => h X hX) hw)

variable {O B}

theorem rcl_wordR_inv {X : Role → D → D → Prop} (hX : ∀ r x y, X r x y → RCl O B r.inverse y x) :
    ∀ {w : List Role} {x y : D}, WordR X w x y →
      WordR (RCl O B) (w.reverse.map Role.inverse) y x := by
  intro w
  induction w with
  | nil => intro x y h; exact h.symm
  | cons r w ih =>
      rintro x y ⟨m, h1, h2⟩
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      exact WordR.append.2 ⟨m, ih h2, ⟨x, hX _ _ _ h1, rfl⟩⟩

theorem rcl_inv (hB : ∀ r x y, B r x y → B r.inverse y x)
    (hinv : ∀ ch ∈ O.chains, ch.inv ∈ O.chains) {r : Role} {x y : D} (h : RCl O B r x y) :
    RCl O B r.inverse y x := by
  have hc := rcl_closed O B
  refine h (fun r x y => RCl O B r.inverse y x) ⟨?_, ?_, ?_, ?_⟩
  · intro r x y h; exact hc.base _ _ _ (hB _ _ _ h)
  · intro r s x y h hrs; exact hc.sub _ _ _ _ h hrs.inverse
  · intro r x y z htr h1 h2; exact hc.trans _ _ _ _ (by simpa using htr) h2 h1
  · intro ch hch x y hw
    have := hc.chain _ (hinv ch hch) y x (rcl_wordR_inv (fun _ _ _ h => h) hw)
    simpa [Chain.inv] using this

/-- On a role no chain reaches, the closure adds nothing to a relation
already closed under hierarchy and transitivity. -/
theorem rcl_free (hsub : ∀ r s x y, B r x y → SubRole O.rias r s → B s x y)
    (htr : ∀ r x y z, r.name ∈ O.trans → B r x y → B r y z → B r x z)
    {r : Role} {x y : D} (h : RCl O B r x y) (hf : ChainFree O r) : B r x y := by
  have key := h (fun r x y => ∀ s, SubRole O.rias r s → ChainFree O s → B s x y)
    ⟨fun r x y h s hrs _ => hsub _ _ _ _ h hrs,
     fun r r' x y h hrr' s hs hsc => h s (hrr'.trans hs) hsc,
     fun r x y z ht h1 h2 s hrs hsc => by
       have hfr : ChainFree O r := fun ch hch hc => hsc ch hch (hc.trans hrs)
       exact hsub _ _ _ _ (htr r x y z ht (h1 r (.refl _) hfr) (h2 r (.refl _) hfr)) hrs,
     fun ch hch x y _ s hs hsc => absurd hs (hsc ch hch)⟩
  exact key r (.refl _) hf

end Closure

/-! ## The translation -/

/-- The fresh atom `(k, t)` above `base`: `t = 0` is the trigger `Y(k)`,
`t = q + 1` the state `X(k, q)`. -/
def fa (base k t : Nat) : Nat := base + Nat.pair k t

theorem fa_not_lt (base k t : Nat) : ¬ fa base k t < base := by unfold fa; omega

theorem fa_unpair (base k t : Nat) : Nat.unpair (fa base k t - base) = (k, t) := by
  simp [fa]

/-- The universals of a concept, with their roles: `∀R.C` gives `(R, C)`,
`∃R.C` gives `(R, ¬C)`. -/
def XC.occ : XC → List (Role × XC)
  | .not c => c.occ
  | .and c d => c.occ ++ d.occ
  | .or c d => c.occ ++ d.occ
  | .some r c => (r, .not c) :: c.occ
  | .all r c => (r, c) :: c.occ
  | .atLeast _ _ c => c.occ
  | .atMost _ _ c => c.occ
  | .allw _ c => c.occ
  | _ => []

/-- The translation: a universal over a role with an automaton becomes its
trigger atom, an existential the negated trigger of `∀R.¬C`. -/
def XC.chTr (aut : Role → Option Aut) (base : Nat) (L : List (Role × XC)) : XC → XC
  | .top => .top
  | .bottom => .bottom
  | .atom a => .atom a
  | .nom i => .nom i
  | .not c => .not (c.chTr aut base L)
  | .and c d => .and (c.chTr aut base L) (d.chTr aut base L)
  | .or c d => .or (c.chTr aut base L) (d.chTr aut base L)
  | .some r c => match aut r with
    | Option.none => .some r (c.chTr aut base L)
    | Option.some _ => .not (.atom (fa base (L.idxOf (r, .not c)) 0))
  | .all r c => match aut r with
    | Option.none => .all r (c.chTr aut base L)
    | Option.some _ => .atom (fa base (L.idxOf (r, c)) 0)
  | .atLeast n r c => .atLeast n r (c.chTr aut base L)
  | .atMost n r c => .atMost n r (c.chTr aut base L)
  | .self r => .self r
  | .allw w c => .allw w c

/-- The axioms of entry `k` (the universal `∀e.1.e.2`): trigger, negative
side, transitions, final states. -/
def entryG (aut : Role → Option Aut) (base : Nat) (L : List (Role × XC)) (k : Nat)
    (e : Role × XC) : List XGCI :=
  match aut e.1 with
  | none => []
  | some A =>
    ⟨.atom (fa base k 0), .atom (fa base k (A.init + 1))⟩ ::
    ⟨.not (.atom (fa base k 0)), .some e.1 (.not (e.2.chTr aut base L))⟩ ::
    (A.delta.map fun t => (⟨.atom (fa base k (t.1 + 1)), .all t.2.1 (.atom (fa base k (t.2.2 + 1)))⟩ : XGCI)) ++
      A.fin.map fun f => (⟨.atom (fa base k (f + 1)), e.2.chTr aut base L⟩ : XGCI)

def entries (aut : Role → Option Aut) (base : Nat) (L : List (Role × XC)) : List XGCI :=
  (List.range L.length).flatMap fun k => match L[k]? with
    | some e => entryG aut base L k e
    | none => []

theorem mem_entries {aut : Role → Option Aut} {base : Nat} {L : List (Role × XC)} {k : Nat}
    {e : Role × XC} (hk : L[k]? = some e) {g : XGCI} (hg : g ∈ entryG aut base L k e) :
    g ∈ entries aut base L := by
  simp only [entries, List.mem_flatMap, List.mem_range]
  refine ⟨k, (List.getElem?_eq_some_iff.1 hk).1, ?_⟩
  rw [hk]; exact hg

theorem entries_mem {aut : Role → Option Aut} {base : Nat} {L : List (Role × XC)} {g : XGCI}
    (hg : g ∈ entries aut base L) : ∃ k e, L[k]? = some e ∧ g ∈ entryG aut base L k e := by
  simp only [entries, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨k, hk, hg⟩ := hg
  cases h : L[k]? with
  | none => rw [h] at hg; simp at hg
  | some e => rw [h] at hg; exact ⟨k, e, h, hg⟩

/-- All universals of the input. -/
def occL (O : XTBox) (A : XABox) : List (Role × XC) :=
  O.gcis.flatMap (fun g => g.lhs.occ ++ g.rhs.occ) ++ A.types.flatMap (fun p => p.2.occ)

/-- **The translated TBox**: translated GCIs plus the automaton axioms; the
role hierarchy and transitivity stay, the chains go. -/
def chElim (aut : Role → Option Aut) (base : Nat) (O : XTBox) (A : XABox) : XTBox where
  gcis := O.gcis.map (fun g => ⟨g.lhs.chTr aut base (occL O A), g.rhs.chTr aut base (occL O A)⟩) ++
    entries aut base (occL O A)
  rias := O.rias
  trans := O.trans
  chains := []

/-- The translated ABox. -/
def chElimA (aut : Role → Option Aut) (base : Nat) (O : XTBox) (A : XABox) : XABox :=
  ⟨A.types.map (fun p => (p.1, p.2.chTr aut base (occL O A))), A.roles, A.diff⟩

/-! ## Conditions on concepts -/

/-- Cardinalities and `Self` only on roles no chain reaches; no word states. -/
def XC.ChOK (O : XTBox) : XC → Prop
  | .not c => c.ChOK O
  | .and c d => c.ChOK O ∧ d.ChOK O
  | .or c d => c.ChOK O ∧ d.ChOK O
  | .some _ c => c.ChOK O
  | .all _ c => c.ChOK O
  | .atLeast _ r c => ChainFree O r ∧ c.ChOK O
  | .atMost _ r c => ChainFree O r ∧ c.ChOK O
  | .self r => ChainFree O r
  | .allw _ _ => False
  | _ => True

/-- Every atom is below `base` (so the automaton atoms are fresh). -/
def XC.AtomsLt (base : Nat) : XC → Prop
  | .atom a => a < base
  | .not c => c.AtomsLt base
  | .and c d => c.AtomsLt base ∧ d.AtomsLt base
  | .or c d => c.AtomsLt base ∧ d.AtomsLt base
  | .some _ c => c.AtomsLt base
  | .all _ c => c.AtomsLt base
  | .atLeast _ _ c => c.AtomsLt base
  | .atMost _ _ c => c.AtomsLt base
  | .allw _ c => c.AtomsLt base
  | _ => True

/-- The SHOIQ + Self conditions, structurally. -/
def XC.SOK (T : XTerm) (inds : List Nat) : XC → Prop
  | .nom i => i ∈ inds
  | .not c => c.SOK T inds
  | .and c d => c.SOK T inds ∧ d.SOK T inds
  | .or c d => c.SOK T inds ∧ d.SOK T inds
  | .some _ c => c.SOK T inds
  | .all _ c => c.SOK T inds
  | .atLeast _ r c => Simple T r ∧ c.SOK T inds
  | .atMost _ r c => Simple T r ∧ c.SOK T inds
  | .self r => Simple T r
  | .allw _ _ => False
  | _ => True

/-- Immediate subconcepts. -/
def XC.kids : XC → List XC
  | .not c => [c]
  | .and c d => [c, d]
  | .or c d => [c, d]
  | .some _ c => [c]
  | .all _ c => [c]
  | .atLeast _ _ c => [c]
  | .atMost _ _ c => [c]
  | .allw _ c => [c]
  | _ => []

/-- A property inherited by subconcepts and kept by negation holds for the
filler of every universal. -/
theorem occ_her {P : XC → Prop} (hP : ∀ c, P c → ∀ d ∈ c.kids, P d) (hn : ∀ c, P c → P (.not c)) :
    ∀ c, P c → ∀ e ∈ c.occ, P e.2 ∧ e.2.occ ⊆ c.occ := by
  intro c
  induction c with
  | not c ih =>
      intro hc e he
      exact ih (hP _ hc c (by simp [XC.kids])) e he
  | and c d ihc ihd =>
      intro hc e he
      simp only [XC.occ, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2⟩ := ihc (hP _ hc c (by simp [XC.kids])) e he
        exact ⟨h1, fun x hx => by simp [XC.occ, h2 hx]⟩
      · obtain ⟨h1, h2⟩ := ihd (hP _ hc d (by simp [XC.kids])) e he
        exact ⟨h1, fun x hx => by simp [XC.occ, h2 hx]⟩
  | or c d ihc ihd =>
      intro hc e he
      simp only [XC.occ, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2⟩ := ihc (hP _ hc c (by simp [XC.kids])) e he
        exact ⟨h1, fun x hx => by simp [XC.occ, h2 hx]⟩
      · obtain ⟨h1, h2⟩ := ihd (hP _ hc d (by simp [XC.kids])) e he
        exact ⟨h1, fun x hx => by simp [XC.occ, h2 hx]⟩
  | some r c ih =>
      intro hc e he
      have hc' := hP _ hc c (by simp [XC.kids])
      simp only [XC.occ, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hn _ hc', fun x hx => by simp only [XC.occ] at hx; simp [XC.occ, hx]⟩
      · obtain ⟨h1, h2⟩ := ih hc' e he
        exact ⟨h1, fun x hx => by simp [XC.occ, h2 hx]⟩
  | all r c ih =>
      intro hc e he
      have hc' := hP _ hc c (by simp [XC.kids])
      simp only [XC.occ, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hc', fun x hx => by simp [XC.occ, hx]⟩
      · obtain ⟨h1, h2⟩ := ih hc' e he
        exact ⟨h1, fun x hx => by simp [XC.occ, h2 hx]⟩
  | atLeast n r c ih =>
      intro hc e he
      exact ih (hP _ hc c (by simp [XC.kids])) e he
  | atMost n r c ih =>
      intro hc e he
      exact ih (hP _ hc c (by simp [XC.kids])) e he
  | allw w c ih =>
      intro hc e he
      exact ih (hP _ hc c (by simp [XC.kids])) e he
  | _ => intro _ e he; simp [XC.occ] at he

theorem occL_her {P : XC → Prop} (hP : ∀ c, P c → ∀ d ∈ c.kids, P d) (hn : ∀ c, P c → P (.not c))
    {O : XTBox} {A : XABox} (hO : ∀ g ∈ O.gcis, P g.lhs ∧ P g.rhs) (hA : ∀ p ∈ A.types, P p.2) :
    ∀ e ∈ occL O A, P e.2 ∧ e.2.occ ⊆ occL O A := by
  intro e he
  simp only [occL, List.mem_append, List.mem_flatMap] at he
  rcases he with ⟨g, hg, he | he⟩ | ⟨p, hp, he⟩
  · obtain ⟨h1, h2⟩ := occ_her hP hn _ (hO g hg).1 e he
    exact ⟨h1, fun x hx => by
      simp only [occL, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨g, hg, Or.inl (h2 hx)⟩⟩
  · obtain ⟨h1, h2⟩ := occ_her hP hn _ (hO g hg).2 e he
    exact ⟨h1, fun x hx => by
      simp only [occL, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨g, hg, Or.inr (h2 hx)⟩⟩
  · obtain ⟨h1, h2⟩ := occ_her hP hn _ (hA p hp) e he
    exact ⟨h1, fun x hx => by
      simp only [occL, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨p, hp, h2 hx⟩⟩

theorem chOK_her (O : XTBox) : ∀ c, XC.ChOK O c → ∀ d ∈ c.kids, XC.ChOK O d := by
  intro c hc d hd
  cases c <;> simp [XC.kids, XC.ChOK] at hc hd ⊢ <;> (try rcases hd with rfl | rfl) <;> simp_all

theorem atomsLt_her (base : Nat) : ∀ c, XC.AtomsLt base c → ∀ d ∈ c.kids, XC.AtomsLt base d := by
  intro c hc d hd
  cases c <;> simp [XC.kids, XC.AtomsLt] at hc hd ⊢ <;> (try rcases hd with rfl | rfl) <;> simp_all

theorem sok_her (T : XTerm) (inds : List Nat) : ∀ c, XC.SOK T inds c → ∀ d ∈ c.kids, XC.SOK T inds d := by
  intro c hc d hd
  cases c <;> simp [XC.kids, XC.SOK] at hc hd ⊢ <;> (try rcases hd with rfl | rfl) <;> simp_all

theorem noNom_her (j : Nat) : ∀ c, XC.NoNom j c → ∀ d ∈ c.kids, XC.NoNom j d := by
  intro c hc d hd
  cases c <;> simp [XC.kids, XC.NoNom] at hc hd ⊢ <;> (try rcases hd with rfl | rfl) <;> simp_all

theorem mem_occ_self {r : Role} {c : XC} {L : List (Role × XC)} (h : (XC.all r c).occ ⊆ L) :
    (r, c) ∈ L := h (by simp [XC.occ])

theorem idx_get {L : List (Role × XC)} {e : Role × XC} (h : e ∈ L) : L[L.idxOf e]? = some e :=
  List.getElem?_idxOf h

/-! ## From a model of the input to a model of the translation -/

section Sound

variable (aut : Role → Option Aut) (base : Nat) (L : List (Role × XC)) {D : Type} (I : XInterp D)

/-- The automaton atoms read off a model: `Y(k)` is `∀e.1.e.2`, `X(k, q)`
holds where every run from `q` ends in `e.2`. -/
def jAtom (a : Nat) (x : D) : Prop :=
  if a < base then I.atom a x else
    match L[(Nat.unpair (a - base)).1]? with
    | none => False
    | some e => match aut e.1 with
      | none => False
      | some A => if (Nat.unpair (a - base)).2 = 0 then I.sat (.all e.1 e.2) x
          else ∀ y, I.Run A ((Nat.unpair (a - base)).2 - 1) x y → I.sat e.2 y

def chJ : XInterp D := { I with atom := jAtom aut base L I }

variable {aut base L I}

theorem chJ_rel (r : Role) (x y : D) : (chJ aut base L I).rel r x y ↔ I.rel r x y := Iff.rfl

theorem chJ_wordRel : ∀ (w : List Role) (x y : D), (chJ aut base L I).wordRel w x y ↔ I.wordRel w x y := by
  intro w
  induction w with
  | nil => intro x y; rfl
  | cons r w ih => intro x y; simp only [XInterp.wordRel, chJ_rel, ih]

theorem chJ_low {a : Nat} (ha : a < base) (x : D) : (chJ aut base L I).atom a x ↔ I.atom a x := by
  simp [chJ, jAtom, ha]

theorem chJ_Y {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A)
    (x : D) : (chJ aut base L I).atom (fa base k 0) x ↔ I.sat (.all e.1 e.2) x := by
  simp [chJ, jAtom, fa_not_lt, fa_unpair, hk, hA]

theorem chJ_X {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A)
    (q : Nat) (x : D) : (chJ aut base L I).atom (fa base k (q + 1)) x ↔
      ∀ y, I.Run A q x y → I.sat e.2 y := by
  simp [chJ, jAtom, fa_not_lt, fa_unpair, hk, hA]

/-- The translation is exact on the read-off atoms. -/
theorem chJ_sat : ∀ c : XC, c.AtomsLt base → c.ChOK O → c.occ ⊆ L → ∀ x,
    (chJ aut base L I).sat (c.chTr aut base L) x ↔ I.sat c x := by
  intro c
  induction c with
  | top => intros; simp [XC.chTr, XInterp.sat]
  | bottom => intros; simp [XC.chTr, XInterp.sat]
  | atom a => intro ha _ _ x; exact chJ_low ha x
  | nom i => intros; simp [XC.chTr, XInterp.sat, chJ]
  | not c ih =>
      intro ha hc ho x
      simp only [XC.chTr, XInterp.sat, ih ha hc ho x]
  | and c d ihc ihd =>
      intro ha hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      have hod : d.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      simp only [XC.chTr, XInterp.sat, ihc ha.1 hc.1 hoc x, ihd ha.2 hc.2 hod x]
  | or c d ihc ihd =>
      intro ha hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      have hod : d.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      simp only [XC.chTr, XInterp.sat, ihc ha.1 hc.1 hoc x, ihd ha.2 hc.2 hod x]
  | some r c ih =>
      intro ha hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      cases haut : aut r with
      | none => simp only [XC.chTr, haut, XInterp.sat, chJ_rel, ih ha hc hoc]
      | some A =>
          have hk := idx_get (ho (by simp [XC.occ] : (r, XC.not c) ∈ (XC.some r c).occ))
          simp only [XC.chTr, haut, XInterp.sat]
          rw [chJ_Y hk (by simpa using haut)]
          simp [XInterp.sat]
  | all r c ih =>
      intro ha hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      cases haut : aut r with
      | none => simp only [XC.chTr, haut, XInterp.sat, chJ_rel, ih ha hc hoc]
      | some A =>
          have hk := idx_get (ho (by simp [XC.occ] : (r, c) ∈ (XC.all r c).occ))
          simp only [XC.chTr, haut]
          exact chJ_Y hk (by simpa using haut) x
  | atLeast n r c ih =>
      intro ha hc ho x
      simp only [XC.chTr, XInterp.sat, chJ_rel, ih ha hc.2 ho]
  | atMost n r c ih =>
      intro ha hc ho x
      simp only [XC.chTr, XInterp.sat, chJ_rel, ih ha hc.2 ho]
  | self r => intros; simp [XC.chTr, XInterp.sat, chJ_rel]
  | allw w c _ => intro _ hc; exact absurd hc id

end Sound

/-! ## Hypotheses on the input -/

/-- Atoms below `base`, cardinalities and `Self` on chain-free roles, no
word states. -/
def ChIn (O : XTBox) (base : Nat) (c : XC) : Prop := c.AtomsLt base ∧ c.ChOK O

theorem chIn_her (O : XTBox) (base : Nat) : ∀ c, ChIn O base c → ∀ d ∈ c.kids, ChIn O base d :=
  fun c hc d hd => ⟨atomsLt_her base c hc.1 d hd, chOK_her O c hc.2 d hd⟩

theorem chIn_not (O : XTBox) (base : Nat) : ∀ c, ChIn O base c → ChIn O base (.not c) :=
  fun _ h => h

theorem occ_gci {O : XTBox} {A : XABox} {g : XGCI} (hg : g ∈ O.gcis) :
    g.lhs.occ ⊆ occL O A ∧ g.rhs.occ ⊆ occL O A :=
  ⟨fun e he => by simp only [occL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inl he⟩,
   fun e he => by simp only [occL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inr he⟩⟩

theorem occ_type {O : XTBox} {A : XABox} {p : Nat × XC} (hp : p ∈ A.types) :
    p.2.occ ⊆ occL O A :=
  fun e he => by simp only [occL, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨p, hp, he⟩

/-- **Soundness of the translation**: a model of TBox (with chains) and
ABox gives a model of the translated TBox and ABox on the same domain, with
the same roles, individuals and input atoms. -/
theorem chElim_sound {O : XTBox} {A : XABox} {aut : Role → Option Aut} {base : Nat}
    (hreg : RegAut O aut) (hO : ∀ g ∈ O.gcis, ChIn O base g.lhs ∧ ChIn O base g.rhs)
    (hA : ∀ p ∈ A.types, ChIn O base p.2) {D : Type} (I : XInterp D) (hI : I.modelsTBox O)
    (hIA : I.modelsABox A) :
    (chJ aut base (occL O A) I).modelsTBox (chElim aut base O A) ∧
      (chJ aut base (occL O A) I).modelsABox (chElimA aut base O A) ∧
      ∀ a, a < base → ∀ x, (chJ aut base (occL O A) I).atom a x ↔ I.atom a x := by
  have hL := occL_her (chIn_her O base) (chIn_not O base) hO hA
  have hrb : I.RBox O := ⟨hI.2.1, hI.2.2.1, hI.2.2.2⟩
  refine ⟨⟨?_, fun a ha x y h => hI.2.1 a ha x y h, fun n hn x y z h1 h2 => hI.2.2.1 n hn x y z h1 h2,
    by simp [chElim]⟩, ⟨?_, fun p hp => hIA.2.1 p hp, fun p hp => hIA.2.2 p hp⟩,
    fun a ha x => chJ_low ha x⟩
  · intro g hg
    simp only [chElim, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g0, hg0, rfl⟩ | hg
    · intro x hx
      have ho := occ_gci (A := A) hg0
      rw [chJ_sat _ (hO g0 hg0).1.1 (hO g0 hg0).1.2 ho.1] at hx
      rw [chJ_sat _ (hO g0 hg0).2.1 (hO g0 hg0).2.2 ho.2]
      exact hI.1 g0 hg0 x hx
    · obtain ⟨k, e, hk, hg⟩ := entries_mem hg
      have he : e ∈ occL O A := List.mem_of_getElem? hk
      obtain ⟨⟨he1, he2⟩, he3⟩ := hL e he
      cases hAu : aut e.1 with
      | none => simp [entryG, hAu] at hg
      | some Au =>
          simp only [entryG, hAu, List.mem_cons, List.mem_append, List.mem_map] at hg
          rcases hg with (rfl | rfl | ⟨t, ht, rfl⟩) | ⟨f, hf, rfl⟩
          · intro x hx
            simp only [XInterp.sat] at hx ⊢
            rw [chJ_Y hk hAu] at hx
            rw [chJ_X hk hAu]
            intro y hrun
            exact hx y (hreg.sound e.1 Au hAu D I hrb x y hrun)
          · intro x hx
            simp only [XInterp.sat] at hx ⊢
            rw [chJ_Y hk hAu] at hx
            simp only [XInterp.sat, not_forall] at hx
            obtain ⟨y, hxy, hy⟩ := hx
            exact ⟨y, hxy, by rw [chJ_sat _ he1 he2 he3]; exact hy⟩
          · intro x hx
            simp only [XInterp.sat] at hx ⊢
            rw [chJ_X hk hAu] at hx
            intro y hxy
            rw [chJ_X hk hAu]
            intro z hz
            exact hx z (.step ht hxy hz)
          · intro x hx
            simp only [XInterp.sat] at hx
            rw [chJ_X hk hAu] at hx
            rw [chJ_sat _ he1 he2 he3]
            exact hx x (.fin hf)
  · intro p hp
    simp only [chElimA, List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    show (chJ aut base (occL O A) I).sat (p0.2.chTr aut base (occL O A)) (I.ind p0.1)
    rw [chJ_sat _ (hA p0 hp0).1 (hA p0 hp0).2 (occ_type hp0)]
    exact hIA.1 p0 hp0

/-! ## From a model of the translation to a model of the input -/

section Complete

variable (O : XTBox) {D : Type} (J : XInterp D)

/-- Roles reinterpreted by the least relation closed under the RBox. -/
def chI : XInterp D := ⟨J.atom, fun n x y => RCl O J.rel ⟨n, false⟩ x y, J.ind⟩

variable {O J}

theorem jrel_inv : ∀ r x y, J.rel r x y → J.rel r.inverse y x :=
  fun r x y h => (J.rel_inverse r y x).2 h

theorem chI_rel (hinv : ∀ ch ∈ O.chains, ch.inv ∈ O.chains) (r : Role) (x y : D) :
    (chI O J).rel r x y ↔ RCl O J.rel r x y := by
  rcases r with ⟨n, b⟩
  cases b
  · simp [XInterp.rel, XInterp.toInterp, Interp.rel, chI]
  · simp only [XInterp.rel, XInterp.toInterp, Interp.rel, chI, if_true]
    constructor
    · intro h; simpa [Role.inverse] using rcl_inv jrel_inv hinv h
    · intro h; simpa [Role.inverse] using rcl_inv jrel_inv hinv h

theorem chI_word (hinv : ∀ ch ∈ O.chains, ch.inv ∈ O.chains) :
    ∀ (w : List Role) (x y : D), (chI O J).wordRel w x y ↔ WordR (RCl O J.rel) w x y := by
  intro w
  induction w with
  | nil => intro x y; rfl
  | cons r w ih => intro x y; simp only [XInterp.wordRel, WordR, chI_rel hinv, ih]

theorem chI_free (hinv : ∀ ch ∈ O.chains, ch.inv ∈ O.chains) (hrias : ∀ a ∈ O.rias, J.modelsRIA a)
    (htr : ∀ n ∈ O.trans, J.TransRole n) {r : Role} (hf : ChainFree O r) (x y : D) :
    (chI O J).rel r x y ↔ J.rel r x y := by
  rw [chI_rel hinv]
  exact ⟨fun h => rcl_free (fun r s x y h hrs => J.subRole_sound hrias hrs x y h)
    (fun r x y z ht h1 h2 => J.rel_trans (htr _ ht) h1 h2) h hf,
    fun h => (rcl_closed O _).base _ _ _ h⟩

variable {aut : Role → Option Aut} {base : Nat} {L : List (Role × XC)}

theorem entry_trig {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A) :
    (⟨.atom (fa base k 0), .atom (fa base k (A.init + 1))⟩ : XGCI) ∈ entries aut base L :=
  mem_entries hk (by simp [entryG, hA])

theorem entry_neg {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A) :
    (⟨.not (.atom (fa base k 0)), .some e.1 (.not (e.2.chTr aut base L))⟩ : XGCI) ∈
      entries aut base L :=
  mem_entries hk (by simp [entryG, hA])

theorem entry_trans {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A)
    {q q' : Nat} {s : Role} (ht : (q, s, q') ∈ A.delta) :
    (⟨.atom (fa base k (q + 1)), .all s (.atom (fa base k (q' + 1)))⟩ : XGCI) ∈ entries aut base L := by
  apply mem_entries hk
  simp only [entryG, hA, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr (Or.inr ⟨(q, s, q'), ht, rfl⟩))

theorem entry_fin {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A)
    {f : Nat} (hf : f ∈ A.fin) :
    (⟨.atom (fa base k (f + 1)), e.2.chTr aut base L⟩ : XGCI) ∈ entries aut base L := by
  apply mem_entries hk
  simp only [entryG, hA, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr ⟨f, hf, rfl⟩

variable (aut base L J) in
/-- The automaton states move along the closed role relation. -/
def Psi (r : Role) (x y : D) : Prop :=
  ∀ k e A, L[k]? = some e → aut e.1 = some A → ∀ q q', (q, r, q') ∈ A.delta →
    J.atom (fa base k (q + 1)) x → J.atom (fa base k (q' + 1)) y

theorem psi_word {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A) :
    ∀ {w : List Role} {x y : D} {q q' : Nat}, WordR (Psi J aut base L) w x y → A.Word q w q' →
      J.atom (fa base k (q + 1)) x → J.atom (fa base k (q' + 1)) y := by
  intro w
  induction w with
  | nil => intro x y q q' h1 h2 hx; simp only [WordR] at h1; simp only [Aut.Word] at h2; subst h1 h2; exact hx
  | cons r w ih =>
      intro x y q q' h1 h2 hx
      obtain ⟨m, hm, hw⟩ := h1
      obtain ⟨m', ht, hw'⟩ := h2
      exact ih hw hw' (hm k e A hk hA q m' ht hx)

theorem psi_closed (hreg : RegAut O aut)
    (hent : ∀ g ∈ entries aut base L, ∀ x, J.sat g.lhs x → J.sat g.rhs x) :
    RClosed O J.rel (Psi J aut base L) where
  base r x y h k e A hk hA q q' ht hx := hent _ (entry_trans hk hA ht) x hx y h
  sub r s x y h hrs k e A hk hA q q' ht hx := h k e A hk hA q q' (hreg.sub e.1 A hA q s q' ht r hrs) hx
  trans r x y z htr h1 h2 k e A hk hA q q' ht hx := by
    obtain ⟨m, h1', h2'⟩ := hreg.trans e.1 A hA q r q' ht htr
    exact h2 k e A hk hA m q' h2' (h1 k e A hk hA q m h1' hx)
  chain ch hch x y hw k e A hk hA q q' ht hx := psi_word hk hA hw (hreg.chain e.1 A hA q q' ch hch ht) hx

/-- The trigger atom of an entry is the universal over the closed role
relation. -/
theorem chI_Y (hreg : RegAut O aut)
    (hent : ∀ g ∈ entries aut base L, ∀ x, J.sat g.lhs x → J.sat g.rhs x)
    {k : Nat} {e : Role × XC} {A : Aut} (hk : L[k]? = some e) (hA : aut e.1 = some A) (x : D) :
    J.atom (fa base k 0) x ↔ ∀ y, RCl O J.rel e.1 x y → J.sat (e.2.chTr aut base L) y := by
  constructor
  · intro hx y hy
    have hX0 := hent _ (entry_trig hk hA) x hx
    obtain ⟨f, hf, hst⟩ := hreg.start e.1 A hA
    have hp := hy (Psi J aut base L) (psi_closed hreg hent) k e A hk hA A.init f hst hX0
    exact hent _ (entry_fin hk hA hf) y hp
  · intro h
    by_contra hY
    obtain ⟨y, hxy, hny⟩ := hent _ (entry_neg hk hA) x hY
    exact hny (h y ((rcl_closed O _).base _ _ _ hxy))

/-- The translation is exact on the reinterpreted roles. -/
theorem chI_sat (hreg : RegAut O aut) (hrias : ∀ a ∈ O.rias, J.modelsRIA a)
    (htr : ∀ n ∈ O.trans, J.TransRole n)
    (hent : ∀ g ∈ entries aut base L, ∀ x, J.sat g.lhs x → J.sat g.rhs x) :
    ∀ c : XC, c.ChOK O → c.occ ⊆ L → ∀ x,
      (chI O J).sat c x ↔ J.sat (c.chTr aut base L) x := by
  have hinv := hreg.inv
  intro c
  induction c with
  | top => intros; simp [XC.chTr, XInterp.sat]
  | bottom => intros; simp [XC.chTr, XInterp.sat]
  | atom a => intros; rfl
  | nom i => intros; rfl
  | not c ih =>
      intro hc ho x
      simp only [XC.chTr, XInterp.sat, ih hc ho x]
  | and c d ihc ihd =>
      intro hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      have hod : d.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      simp only [XC.chTr, XInterp.sat, ihc hc.1 hoc x, ihd hc.2 hod x]
  | or c d ihc ihd =>
      intro hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      have hod : d.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      simp only [XC.chTr, XInterp.sat, ihc hc.1 hoc x, ihd hc.2 hod x]
  | some r c ih =>
      intro hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      cases haut : aut r with
      | none =>
          simp only [XC.chTr, haut, XInterp.sat, chI_free hinv hrias htr (hreg.none r haut),
            ih hc hoc]
      | some A =>
          have hk := idx_get (ho (by simp [XC.occ] : (r, XC.not c) ∈ (XC.some r c).occ))
          simp only [XC.chTr, haut, XInterp.sat]
          rw [chI_Y hreg hent hk haut]
          simp only [XC.chTr, XInterp.sat]
          constructor
          · rintro ⟨y, h1, h2⟩ h
            exact h y ((chI_rel hinv r x y).1 h1) ((ih hc hoc y).1 h2)
          · intro h
            by_contra hn
            apply h
            intro y hy hs
            exact hn ⟨y, (chI_rel hinv r x y).2 hy, (ih hc hoc y).2 hs⟩
  | all r c ih =>
      intro hc ho x
      have hoc : c.occ ⊆ L := fun e he => ho (by simp [XC.occ, he])
      cases haut : aut r with
      | none =>
          simp only [XC.chTr, haut, XInterp.sat, chI_free hinv hrias htr (hreg.none r haut),
            ih hc hoc]
      | some A =>
          have hk := idx_get (ho (by simp [XC.occ] : (r, c) ∈ (XC.all r c).occ))
          simp only [XC.chTr, haut, XInterp.sat]
          rw [chI_Y hreg hent hk haut]
          constructor
          · intro h y hy; exact (ih hc hoc y).1 (h y ((chI_rel hinv r x y).2 hy))
          · intro h y hy; exact (ih hc hoc y).2 (h y ((chI_rel hinv r x y).1 hy))
  | atLeast n r c ih =>
      intro hc ho x
      simp only [XC.chTr, XInterp.sat, chI_free hinv hrias htr hc.1, ih hc.2 ho]
  | atMost n r c ih =>
      intro hc ho x
      simp only [XC.chTr, XInterp.sat, chI_free hinv hrias htr hc.1, ih hc.2 ho]
  | self r =>
      intro hc _ x
      simp only [XC.chTr, XInterp.sat, chI_free hinv hrias htr hc]
  | allw w c _ => intro hc; exact absurd hc id

end Complete

/-- **Completeness of the translation**: a model of the translated TBox and
ABox gives a model of TBox (with chains) and ABox on the same domain, with
the same atoms and individuals; roles are the least relation closed under
hierarchy, transitivity and chains. -/
theorem chElim_complete {O : XTBox} {A : XABox} {aut : Role → Option Aut} {base : Nat}
    (hreg : RegAut O aut) (hO : ∀ g ∈ O.gcis, g.lhs.ChOK O ∧ g.rhs.ChOK O)
    (hA : ∀ p ∈ A.types, p.2.ChOK O) {D : Type} (J : XInterp D)
    (hJ : J.modelsTBox (chElim aut base O A)) (hJA : J.modelsABox (chElimA aut base O A)) :
    (chI O J).modelsTBox O ∧ (chI O J).modelsABox A ∧ ∀ a x, (chI O J).atom a x ↔ J.atom a x := by
  have hinv := hreg.inv
  have hent : ∀ g ∈ entries aut base (occL O A), ∀ x, J.sat g.lhs x → J.sat g.rhs x :=
    fun g hg => hJ.1 g (List.mem_append_right _ hg)
  have hrias : ∀ a ∈ O.rias, J.modelsRIA a := hJ.2.1
  have htr : ∀ n ∈ O.trans, J.TransRole n := hJ.2.2.1
  have hsat := chI_sat hreg hrias htr hent
  have hc := rcl_closed O J.rel
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · intro g hg x hx
    have ho := occ_gci (A := A) hg
    rw [hsat _ (hO g hg).1 ho.1] at hx
    rw [hsat _ (hO g hg).2 ho.2]
    exact hJ.1 _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) x hx
  · intro a ha x y h
    rw [chI_rel hinv] at h ⊢
    exact hc.sub _ _ _ _ h (.step (.refl _) (Or.inl ha))
  · intro n hn x y z h1 h2
    exact hc.trans ⟨n, false⟩ x y z hn h1 h2
  · intro ch hch x y hw
    rw [chI_rel hinv]
    exact hc.chain ch hch x y ((chI_word hinv _ x y).1 hw)
  · intro p hp
    show (chI O J).sat p.2 (J.ind p.1)
    rw [hsat _ (hA p hp) (occ_type hp)]
    exact hJA.1 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  · intro p hp
    exact (chI_rel hinv _ _ _).2 (hc.base _ _ _ (hJA.2.1 p hp))
  · intro p hp
    exact hJA.2.2 p hp

/-! ## The translated input is in the SHOIQ + Self fragment -/

theorem sok_head {T : XTerm} {inds : List Nat} : ∀ {c : XC}, c.SOK T inds → c.ShoiqOK T inds := by
  intro c h
  cases c <;> simp_all [XC.SOK, XC.ShoiqOK]

theorem sok_xsubs {T : XTerm} {inds : List Nat} (tr : List Nat) :
    ∀ c : XC, c.SOK T inds → ∀ d ∈ c.xsubs tr, d.ShoiqOK T inds := by
  intro c
  induction c with
  | not c ih =>
      intro h d hd
      simp only [XC.xsubs, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact sok_head h
      · exact ih h d hd
  | and c e ihc ihe =>
      intro h d hd
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | hd | hd
      · exact sok_head h
      · exact ihc h.1 d hd
      · exact ihe h.2 d hd
  | or c e ihc ihe =>
      intro h d hd
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | hd | hd
      · exact sok_head h
      · exact ihc h.1 d hd
      · exact ihe h.2 d hd
  | some r c ih =>
      intro h d hd
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | hd | hd
      · exact sok_head h
      · rcases XC.mem_variants hd with ⟨_, _, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ <;> simp [XC.ShoiqOK]
      · exact ih h d hd
  | all r c ih =>
      intro h d hd
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | hd | hd
      · exact sok_head h
      · rcases XC.mem_variants hd with ⟨_, _, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ <;> simp [XC.ShoiqOK]
      · exact ih h d hd
  | atLeast n r c ih =>
      intro h d hd
      simp only [XC.xsubs, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact sok_head h
      · exact ih h.2 d hd
  | atMost n r c ih =>
      intro h d hd
      simp only [XC.xsubs, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact sok_head h
      · exact ih h.2 d hd
  | allw w c _ => intro h; exact absurd h id
  | top => intro h d hd; simp [XC.xsubs] at hd; subst hd; exact sok_head h
  | bottom => intro h d hd; simp [XC.xsubs] at hd; subst hd; exact sok_head h
  | atom a => intro h d hd; simp [XC.xsubs] at hd; subst hd; exact sok_head h
  | nom i => intro h d hd; simp [XC.xsubs] at hd; subst hd; exact sok_head h
  | self r => intro h d hd; simp [XC.xsubs] at hd; subst hd; exact sok_head h

theorem sok_congr {T T' : XTerm} {inds : List Nat} (hT : ∀ r, Simple T r → Simple T' r) :
    ∀ c : XC, c.SOK T inds → c.SOK T' inds := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | some r c ih => exact ih
  | all r c ih => exact ih
  | atLeast n r c ih => exact fun h => ⟨hT r h.1, ih h.2⟩
  | atMost n r c ih => exact fun h => ⟨hT r h.1, ih h.2⟩
  | self r => exact hT r
  | _ => exact id

theorem sok_tr {T : XTerm} {inds : List Nat} (aut : Role → Option Aut) (base : Nat)
    (L : List (Role × XC)) : ∀ c : XC, c.SOK T inds → (c.chTr aut base L).SOK T inds := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | some r c ih =>
      intro h
      cases haut : aut r <;> simp only [XC.chTr, haut, XC.SOK] <;> first | trivial | exact ih h
  | all r c ih =>
      intro h
      cases haut : aut r <;> simp only [XC.chTr, haut, XC.SOK] <;> first | trivial | exact ih h
  | atLeast n r c ih => exact fun h => ⟨h.1, ih h.2⟩
  | atMost n r c ih => exact fun h => ⟨h.1, ih h.2⟩
  | _ => exact id

theorem noNom_tr {j : Nat} (aut : Role → Option Aut) (base : Nat) (L : List (Role × XC)) :
    ∀ c : XC, c.NoNom j → (c.chTr aut base L).NoNom j := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | some r c ih =>
      intro h
      cases haut : aut r <;> simp only [XC.chTr, haut, XC.NoNom] <;> first | trivial | exact ih h
  | all r c ih =>
      intro h
      cases haut : aut r <;> simp only [XC.chTr, haut, XC.NoNom] <;> first | trivial | exact ih h
  | atLeast n r c ih => exact ih
  | atMost n r c ih => exact ih
  | _ => exact id

/-- A property of atoms closed under `¬`, `∃`, `∀` that holds for the
translated fillers holds on both sides of every automaton axiom. -/
theorem entries_prop {aut : Role → Option Aut} {base : Nat} {L : List (Role × XC)} {P : XC → Prop}
    (hat : ∀ a, P (.atom a)) (hnot : ∀ c, P c → P (.not c)) (hsome : ∀ r c, P c → P (.some r c))
    (hall : ∀ r c, P c → P (.all r c)) (hL : ∀ e ∈ L, P (e.2.chTr aut base L)) :
    ∀ g ∈ entries aut base L, P g.lhs ∧ P g.rhs := by
  intro g hg
  obtain ⟨k, e, hk, hg⟩ := entries_mem hg
  have he := hL e (List.mem_of_getElem? hk)
  cases hAu : aut e.1 with
  | none => simp [entryG, hAu] at hg
  | some Au =>
      simp only [entryG, hAu, List.mem_cons, List.mem_append, List.mem_map] at hg
      rcases hg with (rfl | rfl | ⟨t, -, rfl⟩) | ⟨f, -, rfl⟩
      · exact ⟨hat _, hat _⟩
      · exact ⟨hnot _ (hat _), hsome _ _ (hnot _ he)⟩
      · exact ⟨hat _, hall _ _ (hat _)⟩
      · exact ⟨hat _, he⟩

/-- The hypotheses on the input: regular automata, and every GCI side and
asserted type meets the chain conditions (`ChIn`) and the SHOIQ + Self
conditions (`SOK`). -/
structure ChFrag (O : XTBox) (A : XABox) (aut : Role → Option Aut) (base : Nat)
    (inds : List Nat) : Prop where
  reg : RegAut O aut
  gcis : ∀ g ∈ O.gcis, (ChIn O base g.lhs ∧ g.lhs.SOK (xtop O) inds) ∧
    (ChIn O base g.rhs ∧ g.rhs.SOK (xtop O) inds)
  types : ∀ p ∈ A.types, ChIn O base p.2 ∧ p.2.SOK (xtop O) inds

section Frag

variable {O : XTBox} {A : XABox} {aut : Role → Option Aut} {base : Nat} {inds : List Nat}

theorem simple_chElim (r : Role) : Simple (xtop O) r → Simple (xtop (chElim aut base O A)) r := id

theorem chFrag_occ (h : ChFrag O A aut base inds) :
    ∀ e ∈ occL O A, (ChIn O base e.2 ∧ e.2.SOK (xtop O) inds) ∧ e.2.occ ⊆ occL O A :=
  occL_her (P := fun c => ChIn O base c ∧ c.SOK (xtop O) inds)
    (fun c hc d hd => ⟨chIn_her O base c hc.1 d hd, sok_her _ inds c hc.2 d hd⟩)
    (fun _ hc => hc) h.gcis h.types

theorem chFrag_shoiq (h : ChFrag O A aut base inds) : (chElim aut base O A).ShoiqFrag inds := by
  refine ⟨rfl, fun g hg d hd => ?_⟩
  have key : g.lhs.SOK (xtop (chElim aut base O A)) inds ∧
      g.rhs.SOK (xtop (chElim aut base O A)) inds := by
    simp only [chElim, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g0, hg0, rfl⟩ | hg
    · exact ⟨sok_congr simple_chElim _ (sok_tr aut base _ _ (h.gcis g0 hg0).1.2),
        sok_congr simple_chElim _ (sok_tr aut base _ _ (h.gcis g0 hg0).2.2)⟩
    · exact entries_prop (P := fun c => c.SOK (xtop (chElim aut base O A)) inds)
        (fun _ => trivial) (fun _ hc => hc) (fun _ _ hc => hc) (fun _ _ hc => hc)
        (fun e he => sok_congr simple_chElim _ (sok_tr aut base _ _ ((chFrag_occ h) e he).1.2)) g hg
  rcases List.mem_append.1 hd with hd | hd
  · exact sok_xsubs _ _ key.1 d hd
  · exact sok_xsubs _ _ key.2 d hd

theorem chFrag_types (h : ChFrag O A aut base inds) :
    ∀ e ∈ (chElimA aut base O A).types.map (·.2) ++ [], ∀ d ∈ e.xsubs (chElim aut base O A).trans,
      d.ShoiqOK (xtop (chElim aut base O A)) inds := by
  intro e he d hd
  simp only [chElimA, List.append_nil, List.map_map, List.mem_map, Function.comp] at he
  obtain ⟨p, hp, rfl⟩ := he
  exact sok_xsubs _ _ (sok_congr simple_chElim _ (sok_tr aut base _ _ (h.types p hp).2)) d hd

theorem chFrag_noNom (h : ChFrag O A aut base inds) {j : Nat}
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j) :
    ∀ g ∈ (chElim aut base O A).gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j := by
  have hL := occL_her (P := XC.NoNom j) (noNom_her j) (fun _ hc => hc) hfresh
    (fun p hp => (hAj.1 p hp).2)
  intro g hg
  simp only [chElim, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩ | hg
  · exact ⟨noNom_tr aut base _ _ (hfresh g0 hg0).1, noNom_tr aut base _ _ (hfresh g0 hg0).2⟩
  · exact entries_prop (P := XC.NoNom j) (fun _ => trivial) (fun _ hc => hc) (fun _ _ hc => hc)
      (fun _ _ hc => hc) (fun e he => noNom_tr aut base _ _ (hL e he).1) g hg

theorem chElimA_fresh {j : Nat} (hAj : A.FreshInd j) : (chElimA aut base O A).FreshInd j := by
  refine ⟨fun p hp => ?_, hAj.2.1, hAj.2.2⟩
  simp only [chElimA, List.mem_map] at hp
  obtain ⟨p0, hp0, rfl⟩ := hp
  exact ⟨(hAj.1 p0 hp0).1, noNom_tr aut base _ _ (hAj.1 p0 hp0).2⟩

/-- Consistency is preserved and reflected by the translation. -/
theorem chElim_inc (h : ChFrag O A aut base inds) :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox (chElim aut base O A) →
        ¬ I.modelsABox (chElimA aut base O A)) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ¬ I.modelsABox A := by
  constructor
  · intro hc D I hI hA
    obtain ⟨h1, h2, -⟩ := chElim_sound h.reg (fun g hg => ⟨(h.gcis g hg).1.1, (h.gcis g hg).2.1⟩)
      (fun p hp => (h.types p hp).1) I hI hA
    exact hc D _ h1 h2
  · intro hc D J hJ hJA
    obtain ⟨h1, h2, -⟩ := chElim_complete h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1.2, (h.gcis g hg).2.1.2⟩) (fun p hp => (h.types p hp).1.2)
      J hJ hJA
    exact hc D _ h1 h2

/-- Subsumption between input atoms is preserved and reflected. -/
theorem chElim_sub (h : ChFrag O A aut base inds) {a b : Nat} (ha : a < base) (hb : b < base) :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox (chElim aut base O A) →
        I.modelsABox (chElimA aut base O A) → ∀ x, I.atom a x → I.atom b x) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A →
        ∀ x, I.atom a x → I.atom b x := by
  constructor
  · intro hc D I hI hA x hx
    obtain ⟨h1, h2, h3⟩ := chElim_sound h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1, (h.gcis g hg).2.1⟩) (fun p hp => (h.types p hp).1) I hI hA
    exact (h3 b hb x).1 (hc D _ h1 h2 x ((h3 a ha x).2 hx))
  · intro hc D J hJ hJA x hx
    obtain ⟨h1, h2, h3⟩ := chElim_complete h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1.2, (h.gcis g hg).2.1.2⟩) (fun p hp => (h.types p hp).1.2)
      J hJ hJA
    exact (h3 b x).1 (hc D _ h1 h2 x ((h3 a x).2 hx))

end Frag

/-! ## The restricted search on the translated input, against OWL -/

section ToOWL

open NS

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
theorem xinc_iff_owl {O : XTBox} {A : XABox} :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox O → ¬ I.modelsABox A) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A) := by
  constructor
  · intro h DM Domain _ J hJ
    obtain ⟨h1, h2⟩ := xofOWL_models J hJ
    exact h _ _ h1 h2
  · intro h D I hI hA
    exact @h OWL.DatatypeMap.trivial D ⟨I.ind 0⟩ _ (xtoOWL_modelA hcn hrn hinm I (I.ind 0) hI hA)

variable {O : XTBox} {A : XABox} {aut : Role → Option Aut} {base : Nat} {inds : List Nat}

include hcn hrn hinm in
/-- **Exact SROIQ + Self consistency for the restricted search.**  On a
TBox with regular role chains (automata `aut`, `RegAut`), the restricted
search on the translated TBox and ABox (automaton states as atoms, chains
dropped) terminates, ends closed or in a complete clash-free state, and
closes exactly when the OWL translation of the input *with its chains* is
inconsistent. -/
theorem owl_rchain_exact (h : ChFrag O A aut base inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds) :
    Acc (fun S' S => RNextC (xtop (chElim aut base O A))
      (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []) S S')
      (NS.init (chElimA aut base O A) inds) ∧
    (RCloses (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (chElimA aut base O A) inds [])
        (NS.init (chElimA aut base O A) inds) ∨
      ∃ S, Relation.ReflTransGen (RNextC (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []))
          (NS.init (chElimA aut base O A) inds) S ∧
        RComplete (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []) S ∧
        ¬ S.Clash (xtop (chElim aut base O A)).rias) ∧
    (RCloses (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (chElimA aut base O A) inds [])
        (NS.init (chElimA aut base O A) inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A)) := by
  have htypes' : ∀ p ∈ (chElimA aut base O A).types, p.1 ∈ inds := by
    intro p hp
    simp only [chElimA, List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    exact htypes p0 hp0
  obtain ⟨hacc, hdec, hiff⟩ := owl_rport_exact_full (cn := cn) (rn := rn) (inm := inm) hcn hrn hinm
    (chFrag_shoiq h) (chFrag_types h) htypes' hroles hdiff hi₀
  refine ⟨hacc, hdec, hiff.trans ?_⟩
  rw [← xinc_iff_owl hcn hrn hinm, ← xinc_iff_owl hcn hrn hinm]
  exact chElim_inc h

/-- Subsumption with respect to TBox (with chains) and ABox through the
translated input and a fresh individual `j`. -/
theorem rchain_subsumption {j a b : Nat} (h : ChFrag O A aut base inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (ha : a < base) (hb : b < base)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    Acc (fun S' S => RNextC (xtop (chElim aut base O A))
      (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []) S S')
      (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ∧
    (RCloses (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds [])
        (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ∨
      ∃ S, Relation.ReflTransGen (RNextC (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []))
          (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) S ∧
        RComplete (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []) S ∧
        ¬ S.Clash (xtop (chElim aut base O A)).rias) ∧
    (RCloses (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds [])
        (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A →
        ∀ x, I.atom a x → I.atom b x) := by
  have htypes' : ∀ p ∈ (chElimA aut base O A).types, p.1 ∈ inds := by
    intro p hp
    simp only [chElimA, List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    exact htypes p0 hp0
  obtain ⟨hacc, hdec, hiff⟩ := r_subsumption_exactA (a := a) (b := b) (E := [])
    (chFrag_shoiq h) hjn (chFrag_noNom h hfresh hAj) (chElimA_fresh hAj) (chFrag_types h)
    htypes' hroles hdiff
  exact ⟨hacc, hdec, hiff.trans (chElim_sub h ha hb)⟩

include hcn hrn hinm in
/-- **Exact OWL subsumption and classification for SROIQ + Self with
regular role chains, under the restricted search.**  For every pair of
input class names `a`, `b`, the search on the translated input with the
test `(a ⊓ ¬b)(j)` terminates, ends closed or in a complete clash-free
state, and closes exactly when TBox (with chains) plus ABox entail
`SubClassOf(a, b)`. -/
theorem owl_rchain_classify {j : Nat} (h : ChFrag O A aut base inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) (a b : Nat) (ha : a < base) (hb : b < base) :
    Acc (fun S' S => RNextC (xtop (chElim aut base O A))
      (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []) S S')
      (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ∧
    (RCloses (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds [])
        (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ∨
      ∃ S, Relation.ReflTransGen (RNextC (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []))
          (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) S ∧
        RComplete (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []) S ∧
        ¬ S.Clash (xtop (chElim aut base O A)).rias) ∧
    (RCloses (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds [])
        (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  obtain ⟨hacc, hdec, hiff⟩ := rchain_subsumption h hjn hfresh hAj ha hb htypes hroles hdiff
  exact ⟨hacc, hdec, hiff.trans (xsub_iff_owl hcn hrn hinm)⟩

end ToOWL

end ContextCalculus.KoncludeHT
