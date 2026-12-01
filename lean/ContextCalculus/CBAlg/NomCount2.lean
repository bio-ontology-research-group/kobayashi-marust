import ContextCalculus.CBAlg.NomCount

/-!
# The Nom test, corrected: roles below a filler role, merges, parents

`NomCount.noNN` (sections 4.72–4.73) closes the filler roles of positive
nominals *upwards* (`nrS`, `Reach`) and asks that no counted role be the
inverse of such a role.  The fifty-fourth session's probes show that this
does not keep KM's run free of the Nom case, because the run invariant of
`km_noNN_model` (anonymous elements carry ground role atoms only along
`Reach` roles) fails on sources that pass `noNN`:

* a nominal under a universal, `⊤ ⊑ ∀r.{o}`, catches every successor along a
  *sub-role* `s ⊑ r`: the successor of `A ⊑ ∃s.B` is `o`, and the anonymous
  element gets `s(x, o)` with `s` not above any filler role; with
  `InverseFunctional(s)` this is the NN case (probe `s54_probes/g4`, source
  `NV.g4` below: `noNN = true`);
* a counted role above a filler role merges a successor into the individual
  (`A ⊑ ∃t.{o}`, `A ⊑ ≤ 1 t`, `A ⊑ ∃r.B`, `r ⊑ t`: the `r`-successor is `o`,
  so `r(x, o)` with `r` below the filler role; probe `g1`, source `NV.g1`);
* a counted role whose inverse is a filler role merges the *parent* into the
  individual (`C ⊑ ∃t.A`, `A ⊑ ∃t⁻.{o}`, `A ⊑ ≤ 1 t⁻`: every `C` is `o`;
  probe `g2`).

KM answers all four probes as HermiT does (it runs Nom); the gap was in the
test.  The corrected test **`noNN2`**:

* `dnS`: the filler roles closed *downwards* (the reverse of `edgeS`); every
  successor that can be sent into a nominal was created along one of them;
* `nr2S`: `dnS` closed upwards (the roles such a successor carries);
* every positive nominal is a role filler; no counted role in `nr2S` (no
  merge into an individual); no counted role whose inverse is in `nr2S` (no
  count at the individual); no creation role `S` (a positive existential or
  at-least restriction) with `S⁻` in `dnS` (no parent sent into a nominal).

**`noNN2_sound`** gives the propositional reading (`Down`, `Reach2`),
**`nn_trQG2`** the obligation `RealEOK.nn` from the weaker run invariant
(ground role atoms of anonymous elements along `Reach2` roles), and
**`km_noNN2_model`** the model of `RedirectEq` for such sources.  The
non-vacuity witnesses: `nv_g4_old`/`nv_g4_new` and `nv_g1_old`/`nv_g1_new`
(the probes pass `noNN` and fail `noNN2`), `nv_pass2` (the source shaped like
ore_ont_16708 passes `noNN2`), `nv_km_noNN2_model` (every hypothesis of
`km_noNN2_model` on one source, with an anonymous element pointing into the
nominal).

What is still not proved is the run invariant itself and `RealEOK0` from
KM's closure conditions (docs/CB-ALGORITHM-PROOF.md section 4.74).
-/

namespace ContextCalculus.CBAlg.NomCount

open ContextCalculus.CBAlg Front FrontQG FrontRIA FrontABox Composed ComposedI ComposedX RedirectEq
  Redirect SyncEq

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-! ## Creation roles -/

/-- Roles along which a class expression creates successors (positive
existentials, negative universals). -/
def gcre : Bool → GConcept CN RN → List (RSym RN)
  | _, .top => []
  | _, .bot => []
  | _, .atom _ => []
  | p, .not C => gcre (!p) C
  | p, .and C D => gcre p C ++ gcre p D
  | p, .or C D => gcre p C ++ gcre p D
  | p, .ex R C => (if p then [rsym R] else []) ++ gcre p C
  | p, .all R C => (if p then [] else [rsym R]) ++ gcre p C

/-- The same in negation normal form. -/
def ccre : Bool → Concept CN RN → List (RSym RN)
  | _, .top => []
  | _, .bot => []
  | _, .atom _ => []
  | _, .natom _ => []
  | p, .and C D => ccre p C ++ ccre p D
  | p, .or C D => ccre p C ++ ccre p D
  | p, .ex R C => (if p then [rsym R] else []) ++ ccre p C
  | p, .all R C => (if p then [] else [rsym R]) ++ ccre p C

def axCre : Axiom CN RN → List (RSym RN)
  | .sub C D => gcre false C ++ gcre true D
  | .rsub _ _ => []

def cardCre : CAxG CN RN → List (RSym RN)
  | .atLeast _ A r C => ccre false A ++ [rsym r] ++ ccre true C
  | .atMost _ A _ C => ccre false A ++ ccre false C
  | .atLeastRec _ _ C A => ccre false C ++ ccre true A
  | .func _ => []

/-- The creation roles of the source. -/
def creS (s : Src CN RN Ind) : List (RSym RN) :=
  s.O.flatMap axCre ++ s.X.flatMap cardCre ++ s.Ab.cas.flatMap (fun p => gcre true p.1)

/-! ## The closures and the test -/

/-- The role edges read backwards. -/
def redS (s : Src CN RN Ind) : List (RSym RN × RSym RN) := (edgeS s).map (fun e => (e.2, e.1))

/-- The filler roles closed downwards. -/
def dnS (nom : Ind → CN) (s : Src CN RN Ind) : List (RSym RN) :=
  iterL (redS s) ((redS s).length + 1) ((occS nom s).filterMap id)

/-- And then upwards. -/
def nr2S (nom : Ind → CN) (s : Src CN RN Ind) : List (RSym RN) :=
  iterL (edgeS s) ((edgeS s).length + 1) (dnS nom s)

/-- **The corrected test.** -/
def noNN2 (nom : Ind → CN) (s : Src CN RN Ind) : Bool :=
  (occS nom s).all (fun u => u.isSome) &&
    (redS s).all (fun e => !(memB e.1 (dnS nom s)) || memB e.2 (dnS nom s)) &&
    (edgeS s).all (fun e => !(memB e.1 (nr2S nom s)) || memB e.2 (nr2S nom s)) &&
    (cntS s).all (fun T => !(memB T (nr2S nom s)) && !(memB (rinv T) (nr2S nom s))) &&
    (creS s).all (fun S => !(memB (rinv S) (dnS nom s)))

/-- Roles below a filler role of a positive nominal. -/
def Down (nom : Ind → CN) (s : Src CN RN Ind) (R : RSym RN) : Prop :=
  ∃ S, some S ∈ occS nom s ∧ Relation.ReflTransGen (fun a b => (b, a) ∈ edgeS s) S R

/-- Roles above a role below a filler role. -/
def Reach2 (nom : Ind → CN) (s : Src CN RN Ind) (R : RSym RN) : Prop :=
  ∃ D, Down nom s D ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ edgeS s) D R

theorem reach_reach2 {nom : Ind → CN} {s : Src CN RN Ind} {R : RSym RN} (h : Reach nom s R) :
    Reach2 nom s R := by
  obtain ⟨S, hS, hp⟩ := h
  exact ⟨S, ⟨S, hS, .refl⟩, hp⟩

/-- A list closed under a relation contains everything reachable from its
members. -/
theorem closed_reach {E : List (RSym RN × RSym RN)} {L : List (RSym RN)}
    (hcl : ∀ e ∈ E, (!(memB e.1 L) || memB e.2 L) = true) {a b : RSym RN} (ha : a ∈ L)
    (hp : Relation.ReflTransGen (fun x y => (x, y) ∈ E) a b) : b ∈ L := by
  induction hp with
  | refl => exact ha
  | tail _ hxy ih =>
    have := hcl _ hxy
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | h1
    · rw [← Bool.not_eq_true, memB_iff] at h1; exact absurd ih h1
    · exact memB_iff.1 h1

theorem mem_redS {s : Src CN RN Ind} {a b : RSym RN} : (a, b) ∈ redS s ↔ (b, a) ∈ edgeS s := by
  simp only [redS, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨(b, a), h, rfl, rfl⟩

/-- **Soundness of the corrected test.** -/
theorem noNN2_sound {nom : Ind → CN} {s : Src CN RN Ind} (h : noNN2 nom s = true) :
    (∀ u ∈ occS nom s, u.isSome = true) ∧
      (∀ T ∈ cntS s, ¬ Reach2 nom s T ∧ ¬ Reach2 nom s (rinv T)) ∧
      ∀ S ∈ creS s, ¬ Down nom s (rinv S) := by
  simp only [noNN2, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hocc, hdn⟩, hnr⟩, hcnt⟩, hcre⟩ := h
  have hD : ∀ R, Down nom s R → R ∈ dnS nom s := by
    rintro R ⟨S, hS, hp⟩
    have h0 : S ∈ dnS nom s := sub_iterL _ _ _ S (List.mem_filterMap.2 ⟨some S, hS, rfl⟩)
    refine closed_reach (E := redS s) hdn h0 ?_
    exact Relation.ReflTransGen.mono (fun a b hab => mem_redS.2 hab) hp
  have hR : ∀ R, Reach2 nom s R → R ∈ nr2S nom s := by
    rintro R ⟨D, hDd, hp⟩
    exact closed_reach hnr (sub_iterL _ _ _ D (hD D hDd)) hp
  refine ⟨hocc, fun T hT => ?_, fun S hS hd => ?_⟩
  · have := hcnt T hT
    simp only [Bool.not_eq_true'] at this
    rw [← Bool.not_eq_true, memB_iff, ← Bool.not_eq_true, memB_iff] at this
    exact ⟨fun h' => this.1 (hR _ h'), fun h' => this.2 (hR _ h')⟩
  · have := hcre S hS
    simp only [Bool.not_eq_true'] at this
    rw [← Bool.not_eq_true, memB_iff] at this
    exact this (hD _ hd)

/-- **`RealEOK.nn` from the corrected test**, with the weaker run invariant
(ground role atoms of anonymous elements along `Reach2` roles). -/
theorem nn_of_noNN2 {F Con E : Type} [DecidableEq F] [DecidableEq Con] {nom : Ind → CN}
    {s : Src CN RN Ind} (h : noNN2 nom s = true)
    {O : List (OClauseE F Con (RSym RN))} {r : RealE F Con (RSym RN) Ind E}
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → Reach2 nom s R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → Reach2 nom s (rinv R))
    (hcnt : ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body,
      (∀ R j, g = .out R (.z j) → R ∈ cntS s) ∧ (∀ R j, g = .inn R (.z j) → rinv R ∈ cntS s)) :
    ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body, ∀ n o, (∀ o', n ≠ r.ind o') →
      (∀ R j, g = .out R (.z j) → ¬ r.V n (.ri R o)) ∧
        (∀ R j, g = .inn R (.z j) → ¬ r.V n (.ro R o)) := by
  have hs := (noNN2_sound h).2.1
  refine nn_of_roles (NRo := Reach2 nom s) (NRi := fun R => Reach2 nom s (rinv R)) hro hri ?_
  intro oc hoc hno g hg
  refine ⟨fun R j hgR hR => (hs R ((hcnt oc hoc hno g hg).1 R j hgR)).2 hR, fun R j hgR hR => ?_⟩
  have := (hs (rinv R) ((hcnt oc hoc hno g hg).2 R j hgR)).2
  rw [rinv_rinv] at this
  exact this hR

/-- The test also keeps every counted guard away from the ground role atoms
of anonymous elements in the *forward* direction: under the run invariant a
clause with several neighbours never has an individual as the target of a
guard at an anonymous element (no merge `f(x) ≈ o`, `y ≈ o`). -/
theorem fwd_of_noNN2 {F Con E : Type} [DecidableEq F] [DecidableEq Con] {nom : Ind → CN}
    {s : Src CN RN Ind} (h : noNN2 nom s = true)
    {O : List (OClauseE F Con (RSym RN))} {r : RealE F Con (RSym RN) Ind E}
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → Reach2 nom s R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → Reach2 nom s (rinv R))
    (hcnt : ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body,
      (∀ R j, g = .out R (.z j) → R ∈ cntS s) ∧ (∀ R j, g = .inn R (.z j) → rinv R ∈ cntS s)) :
    ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body, ∀ n o, Anon r n →
      (∀ R j, g = .out R (.z j) → ¬ r.V n (.ro R o)) ∧
        (∀ R j, g = .inn R (.z j) → ¬ r.V n (.ri R o)) := by
  have hs := (noNN2_sound h).2.1
  intro oc hoc hno g hg n o han
  exact ⟨fun R j hgR hv => (hs R ((hcnt oc hoc hno g hg).1 R j hgR)).1 (hro n o R han hv),
    fun R j hgR hv => (hs (rinv R) ((hcnt oc hoc hno g hg).2 R j hgR)).1 (hri n o R han hv)⟩

section Clauses

variable (intro : Concept CN RN → Bool)

theorem nn_trQG2 {E : Type} {nom : Ind → CN}
    {s : Src CN RN Ind} (hN : noNN2 nom s = true) (rs : List RN)
    {r : RealE (FrontQ.FQ CN RN) (CSym CN RN) (RSym RN) Ind E}
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → Reach2 nom s R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → Reach2 nom s (rinv R)) :
    ∀ oc ∈ trQG intro s.O rs s.X, ¬ One oc → ∀ g ∈ oc.body, ∀ n o, (∀ o', n ≠ r.ind o') →
      (∀ R j, g = .out R (.z j) → ¬ r.V n (.ri R o)) ∧
        (∀ R j, g = .inn R (.z j) → ¬ r.V n (.ro R o)) :=
  nn_of_noNN2 hN hro hri (hcnt_trQG intro s rs)

/-- **The model without Nom, corrected test.**  For a source with `noNN2`,
a realisation of KM's clauses meeting `RealEOK0` and the run invariant
(anonymous elements carry ground role atoms only along `Reach2` roles)
gives a model with the exact nominal semantics. -/
theorem km_noNN2_model {E : Type} {nom : Ind → CN} {nomR : Ind → CSym CN RN}
    {s : Src CN RN Ind} (hN : noNN2 nom s = true) (rs : List RN)
    {r : RealE (FrontQ.FQ CN RN) (CSym CN RN) (RSym RN) Ind E}
    (h0 : RealEOK0 (trQG intro s.O rs s.X) nomR r)
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → Reach2 nom s R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → Reach2 nom s (rinv R)) :
    ModelE r.interp (trQG intro s.O rs s.X) ∧ (∀ o e, r.interp.conc (nomR o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) :=
  let h := redirectE_model (eshape_trQG intro s.O rs s.X)
    { toRealEOK0 := h0, nn := nn_trQG2 intro hN rs hro hri }
  ⟨h.1, h.2.1, h.2.2.1⟩

end Clauses

/-! ## Non-vacuity -/

namespace NV

inductive C4 | a | b | c | d | nO
  deriving DecidableEq
inductive R4 | t | r | s
  deriving DecidableEq
inductive I4 | o
  deriving DecidableEq

def nom4 : I4 → C4 := fun _ => .nO

/-- Probe `g4`: `A ⊑ ∃s.B`, `s ⊑ r`, `⊤ ⊑ ∀r.{o}`, `InverseFunctional(s)`
(as `Functional(s⁻)`), `C ⊑ ∃t.(A ⊓ D) ⊓ ∃t.(A ⊓ ¬D)`. -/
def g4 : Src C4 R4 I4 where
  O := [.sub (.atom .a) (.ex (.name .s) (.atom .b)),
    .sub .top (.all (.name .r) (.atom .nO)),
    .sub (.atom .c) (.and (.ex (.name .t) (.and (.atom .a) (.atom .d)))
      (.ex (.name .t) (.and (.atom .a) (.not (.atom .d)))))]
  X := [.func (.inv .s)]
  Rb := ⟨[(.inl .s, .inl .r)], []⟩
  Ab := ⟨[], []⟩
  S := [.o]
  negs := []
  diffs := []

/-- `g4` passes the test of section 4.73 ... -/
theorem nv_g4_old : noNN nom4 g4 = true := by decide

/-- ... and fails the corrected one (the inverse of the counted `s⁻` lies
below the filler role `r`). -/
theorem nv_g4_new : noNN2 nom4 g4 = false := by decide

/-- Probe `g1`: `A ⊑ ∃t.{o}`, `A ⊑ ≤ 1 t`, `A ⊑ ∃r.B`, `r ⊑ t`,
`InverseFunctional(r)`, `C ⊑ ∃s.(A ⊓ D) ⊓ ∃s.(A ⊓ ¬D)`. -/
def g1 : Src C4 R4 I4 where
  O := [.sub (.atom .a) (.ex (.name .t) (.atom .nO)),
    .sub (.atom .a) (.ex (.name .r) (.atom .b)),
    .sub (.atom .c) (.and (.ex (.name .s) (.and (.atom .a) (.atom .d)))
      (.ex (.name .s) (.and (.atom .a) (.not (.atom .d)))))]
  X := [.atMost 1 (.atom .a) (.name .t) .top, .func (.inv .r)]
  Rb := ⟨[(.inl .r, .inl .t)], []⟩
  Ab := ⟨[], []⟩
  S := [.o]
  negs := []
  diffs := []

theorem nv_g1_old : noNN nom4 g1 = true := by decide
theorem nv_g1_new : noNN2 nom4 g1 = false := by decide

/-- Probe `g2`: `C ⊑ ∃t.A`, `A ⊑ ∃t⁻.{o}`, `A ⊑ ≤ 1 t⁻`. -/
def g2 : Src C4 R4 I4 where
  O := [.sub (.atom .c) (.ex (.name .t) (.atom .a)),
    .sub (.atom .a) (.ex (.inv .t) (.atom .nO))]
  X := [.atMost 1 (.atom .a) (.inv .t) .top]
  Rb := ⟨[], []⟩
  Ab := ⟨[(.atom .d, .o)], []⟩
  S := [.o]
  negs := []
  diffs := []

theorem nv_g2_old : noNN nom4 g2 = true := by decide
theorem nv_g2_new : noNN2 nom4 g2 = false := by decide

/-- The source shaped like ore_ont_16708 passes the corrected test too. -/
theorem nv_pass2 : noNN2 nomN pass = true := by decide

theorem nv_joint2 : noNN2 nomJ joint = true := by decide

/-- **Non-vacuity of `km_noNN2_model`**: every hypothesis on `joint`, with an
anonymous element pointing into the nominal. -/
theorem nv_km_noNN2_model :
    ModelE rJ.interp (FrontQG.trQG introJ joint.O [] joint.X) ∧
      (∀ q e, rJ.interp.conc (nomRJ q) e ↔ e = rJ.ind q) ∧
      Anon rJ none ∧ rJ.V none (.ro (.inl .manuf) .sigma) := by
  have hro : ∀ n q R, Anon rJ n → rJ.V n (.ro R q) → Reach2 nomJ joint R := by
    intro n p R _ hv
    rcases n with _ | o'
    · simp only [rJ, VJ] at hv
      obtain ⟨rfl, -⟩ := hv
      exact reach_reach2 ⟨.inl .manuf, by simp [occS, joint, gocc, isNom, nomJ, rsym],
        Relation.ReflTransGen.refl⟩
    · simp [rJ, VJ] at hv
  have hri : ∀ n q R, Anon rJ n → rJ.V n (.ri R q) → Reach2 nomJ joint (rinv R) := by
    intro n p R _ hv
    rcases n with _ | o' <;> simp [rJ, VJ] at hv
  obtain ⟨hm, hn, -⟩ := km_noNN2_model introJ nv_joint2 [] h0J hro hri
  exact ⟨hm, hn, fun p h => by simp [rJ] at h, by simp [rJ, VJ]⟩

end NV

end ContextCalculus.CBAlg.NomCount
