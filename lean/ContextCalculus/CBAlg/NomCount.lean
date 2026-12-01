import ContextCalculus.CBAlg.ComposedX
import ContextCalculus.CBAlg.RedirectEq

/-!
# When the Nom rule cannot fire: a checked syntactic test

KM's nominal route runs the calculus of Tena Cucala, Cuenca Grau and Horrocks
(IJCAI 2018).  Its Nom rule fires only when an at-most clause is matched with
its centre at an individual `o` and a neighbour that is an anonymous element
pointing into `o` (the "NN" case, docs/CB-ALGORITHM-PROOF.md section 4.72).
An anonymous element points into `o` only along a role that can carry an
edge into a nominal: a role with a positive occurrence of `{o}` as its
filler, and everything above it in the role hierarchy (role inclusions, their
inverse mirrors, and the last letter of a role chain).  The counting happens
at `o` along the inverse.  So if no counted role is the inverse of such a
role, and no nominal occurs at positive polarity outside a role filler, Nom
never fires.

* `occS`: the positive occurrences of nominal names in the source (`some R`:
  as a filler of `R`, `none`: elsewhere); `cntS`: the counted roles (at-most,
  `≥ n R.C ⊑ A`, functionality); `edgeS`: the role edges (inclusions and
  their mirrors, chains); `nrS`: the role closure of the filler roles,
  computed by iteration.
* **`noNN`** (a `Bool`, so `decide` checks it on a concrete source): every
  positive nominal is a role filler, `nrS` is closed under `edgeS`, and no
  counted role has its inverse in `nrS`.
* **`noNN_sound`**: if `noNN s` then no counted role `T` has `T⁻` reachable
  from a filler role (`Reach`), the propositional statement.
* **`nn_of_noNN`**: together with the two facts about the run that the
  test is about (anonymous elements carry ground role atoms only along
  reachable roles; the guards of KM's clauses with several neighbours are
  counted roles), `noNN` gives the obligation `RealEOK.nn` of
  `RedirectEq.redirectE_model`.
* Non-vacuity (`NV`): a source shaped like ore_ont_16708 (a `hasValue`
  filler and an exact cardinality on another role, with an ABox) passes
  (`nv_pass`); the probe `nn2` (`A ⊑ ∃r.{o}`, `{o} ⊑ ≤ 2 r⁻.A`) fails
  (`nv_fail`); a role inclusion lifting the filler role into a counted
  inverse fails too (`nv_fail_sub`).
-/

namespace ContextCalculus.CBAlg.NomCount

open ContextCalculus.CBAlg Front FrontQG FrontRIA FrontABox Composed ComposedI ComposedX RedirectEq
  Redirect SyncEq

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- The inverse of a role symbol. -/
def rinv : RSym RN → RSym RN
  | .inl r => .inr r
  | .inr r => .inl r

@[simp] theorem rinv_rinv (R : RSym RN) : rinv (rinv R) = R := by cases R <;> rfl

/-- Positive occurrences of nominal names in a class expression with general
negation; `u` is the role whose filler we are in. -/
def gocc (isN : CN → Bool) : Bool → Option (RSym RN) → GConcept CN RN → List (Option (RSym RN))
  | _, _, .top => []
  | _, _, .bot => []
  | p, u, .atom A => if p && isN A then [u] else []
  | p, u, .not C => gocc isN (!p) u C
  | p, u, .and C D => gocc isN p u C ++ gocc isN p u D
  | p, u, .or C D => gocc isN p u C ++ gocc isN p u D
  | p, _, .ex R C => gocc isN p (some (rsym R)) C
  | p, _, .all R C => gocc isN p (some (rsym R)) C

/-- The same in negation normal form. -/
def cocc (isN : CN → Bool) : Bool → Option (RSym RN) → Concept CN RN → List (Option (RSym RN))
  | _, _, .top => []
  | _, _, .bot => []
  | p, u, .atom A => if p && isN A then [u] else []
  | p, u, .natom A => if !p && isN A then [u] else []
  | p, u, .and C D => cocc isN p u C ++ cocc isN p u D
  | p, u, .or C D => cocc isN p u C ++ cocc isN p u D
  | p, _, .ex R C => cocc isN p (some (rsym R)) C
  | p, _, .all R C => cocc isN p (some (rsym R)) C

def axOcc (isN : CN → Bool) : Axiom CN RN → List (Option (RSym RN))
  | .sub C D => gocc isN false none C ++ gocc isN true none D
  | .rsub _ _ => []

def cardOcc (isN : CN → Bool) : CAxG CN RN → List (Option (RSym RN))
  | .atLeast _ A r C => cocc isN false none A ++ cocc isN true (some (rsym r)) C
  | .atMost _ A r C => cocc isN false none A ++ cocc isN false (some (rsym r)) C
  | .atLeastRec _ r C A => cocc isN false (some (rsym r)) C ++ cocc isN true none A
  | .func _ => []

/-- The nominal names of the source. -/
def isNom (nom : Ind → CN) (S : List Ind) (A : CN) : Bool := S.any (fun o => decide (nom o = A))

/-- All positive occurrences of nominal names (TBox, number restrictions,
class assertions). -/
def occS (nom : Ind → CN) (s : Src CN RN Ind) : List (Option (RSym RN)) :=
  s.O.flatMap (axOcc (isNom nom s.S)) ++ s.X.flatMap (cardOcc (isNom nom s.S)) ++
    s.Ab.cas.flatMap (fun p => gocc (isNom nom s.S) true none p.1)

/-- The counted roles: at-most, `≥ n R.C ⊑ A` (at-most of its complement),
functionality. -/
def cntS (s : Src CN RN Ind) : List (RSym RN) :=
  s.X.filterMap fun
    | .atMost _ _ r _ => some (rsym r)
    | .atLeastRec _ r _ _ => some (rsym r)
    | .func r => some (rsym r)
    | .atLeast _ _ _ _ => none

/-- Role edges: an edge of `R` lies also in `R'` (inclusions in both
directions of reading, role chains at their last letter). -/
def edgeS (s : Src CN RN Ind) : List (RSym RN × RSym RN) :=
  s.Rb.sub.flatMap (fun p => [p, (rinv p.1, rinv p.2)]) ++
    s.Rb.chain.flatMap (fun c => [(c.2.1, c.2.2), (rinv c.1, rinv c.2.2)]) ++
    s.O.flatMap (fun
      | .rsub R R' => [(rsym R, rsym R'), (rinv (rsym R), rinv (rsym R'))]
      | .sub _ _ => [])

/-- Membership as a `Bool`. -/
def memB (x : RSym RN) (L : List (RSym RN)) : Bool := L.any (fun y => decide (y = x))

theorem memB_iff {x : RSym RN} {L : List (RSym RN)} : memB x L = true ↔ x ∈ L := by
  simp [memB, List.any_eq_true]

/-- One closure step. -/
def stepL (E : List (RSym RN × RSym RN)) (L : List (RSym RN)) : List (RSym RN) :=
  L ++ (E.filter (fun e => memB e.1 L)).map Prod.snd

def iterL (E : List (RSym RN × RSym RN)) : ℕ → List (RSym RN) → List (RSym RN)
  | 0, L => L
  | n + 1, L => iterL E n (stepL E L)

/-- The roles that may carry an edge into a nominal, computed. -/
def nrS (nom : Ind → CN) (s : Src CN RN Ind) : List (RSym RN) :=
  iterL (edgeS s) ((edgeS s).length + 1) ((occS nom s).filterMap id)

/-- **The test**: positive nominals only as role fillers, the closure is
complete, and no counted role is the inverse of a role into a nominal. -/
def noNN (nom : Ind → CN) (s : Src CN RN Ind) : Bool :=
  (occS nom s).all (fun u => u.isSome) &&
    (edgeS s).all (fun e => !(memB e.1 (nrS nom s)) || memB e.2 (nrS nom s)) &&
    (cntS s).all (fun T => !(memB (rinv T) (nrS nom s)))

/-- The same on a source with Self axioms. -/
def noNNX (nom : Ind → CN) (s : SrcX CN RN Ind) : Bool := noNN nom s.src.base

/-- Roles reachable from a role filler of a positive nominal. -/
def Reach (nom : Ind → CN) (s : Src CN RN Ind) (R : RSym RN) : Prop :=
  ∃ S, some S ∈ occS nom s ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ edgeS s) S R

theorem sub_iterL (E : List (RSym RN × RSym RN)) :
    ∀ n (L : List (RSym RN)), ∀ x ∈ L, x ∈ iterL E n L := by
  intro n
  induction n with
  | zero => intro L x hx; exact hx
  | succ n ih =>
    intro L x hx
    exact ih _ x (show x ∈ L ++ _ from List.mem_append_left _ hx)

/-- **Soundness of the test.** -/
theorem noNN_sound {nom : Ind → CN} {s : Src CN RN Ind} (h : noNN nom s = true) :
    (∀ u ∈ occS nom s, u.isSome = true) ∧ ∀ T ∈ cntS s, ¬ Reach nom s (rinv T) := by
  simp only [noNN, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hocc, hcl⟩, hcnt⟩ := h
  refine ⟨hocc, fun T hT hR => ?_⟩
  obtain ⟨S, hS, hpath⟩ := hR
  have hstart : S ∈ nrS nom s :=
    sub_iterL _ _ _ S (List.mem_filterMap.2 ⟨some S, hS, rfl⟩)
  have hreach : ∀ R, Relation.ReflTransGen (fun a b => (a, b) ∈ edgeS s) S R →
      R ∈ nrS nom s := by
    intro R hp
    induction hp with
    | refl => exact hstart
    | tail _ hab ih =>
      have := hcl _ hab
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h1 | h1
      · rw [← Bool.not_eq_true, memB_iff] at h1; exact absurd ih h1
      · exact memB_iff.1 h1
  have := hcnt T hT
  simp only [Bool.not_eq_true'] at this
  rw [← Bool.not_eq_true, memB_iff] at this
  exact this (hreach _ hpath)

/-- **`RealEOK.nn` from the test.**  `Rol = RSym RN`; `ind`, the valuation
and the clause list are those of a realisation `r` and KM's clauses `O`.
`hro`, `hri`: anonymous elements carry ground role atoms only along roles
into a nominal (`R(x, o)` with `R` reachable, `R(o, x)` with `R⁻`
reachable); `hcnt`: the guards of clauses with several neighbours are
counted roles (`R(x, z)` counts `R`, `R(z, x)` counts `R⁻`). -/
theorem nn_of_noNN {F Con E : Type} [DecidableEq F] [DecidableEq Con] {nom : Ind → CN}
    {s : Src CN RN Ind} (h : noNN nom s = true)
    {O : List (OClauseE F Con (RSym RN))} {r : RealE F Con (RSym RN) Ind E}
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → Reach nom s R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → Reach nom s (rinv R))
    (hcnt : ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body,
      (∀ R j, g = .out R (.z j) → R ∈ cntS s) ∧ (∀ R j, g = .inn R (.z j) → rinv R ∈ cntS s)) :
    ∀ oc ∈ O, ¬ One oc → ∀ g ∈ oc.body, ∀ n o, (∀ o', n ≠ r.ind o') →
      (∀ R j, g = .out R (.z j) → ¬ r.V n (.ri R o)) ∧
        (∀ R j, g = .inn R (.z j) → ¬ r.V n (.ro R o)) := by
  have hs := (noNN_sound h).2
  refine nn_of_roles (NRo := Reach nom s) (NRi := fun R => Reach nom s (rinv R)) hro hri ?_
  intro oc hoc hno g hg
  refine ⟨fun R j hgR hR => hs R ((hcnt oc hoc hno g hg).1 R j hgR) hR, fun R j hgR hR => ?_⟩
  have := hs (rinv R) ((hcnt oc hoc hno g hg).2 R j hgR)
  rw [rinv_rinv] at this
  exact this hR

/-! ## KM's clauses: the guards of clauses with several neighbours are counted

On KM's clausification with general number restrictions (`FrontQG.trQG`:
the clauses of `Front.tr` and of the definers, read as clauses with equality,
and the clauses of the number restrictions), every clause that is not
`RedirectEq.One` comes from an at-most restriction, a `≥ n R.C ⊑ A` or a
functionality axiom, or is an at-least clause without neighbours, and its body
role atoms are `R(x, zᵢ)` with `R` counted.  This discharges `hcnt` of
`nn_of_noNN` for KM's clauses. -/

section Clauses

open FrontQ FrontCard FrontPos FrontSRIQG

theorem liftA_term (a : OA (FSym CN RN) (CSym CN RN) (RSym RN)) :
    (liftA a).term? = a.term?.map liftT := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩ <;> rfl

theorem liftT_z {t : OT (FSym CN RN)} {j : ℕ} : liftT t = .z j ↔ t = .z j := by
  rcases t with k | g <;> simp [liftT]

theorem liftA_guards {a : OA (FSym CN RN) (CSym CN RN) (RSym RN)} {j : ℕ} :
    (liftA a).guards j ↔ a.guards j := by
  rcases a with B | ⟨B, k | g⟩ | ⟨R, k | g⟩ | ⟨R, k | g⟩ <;> simp [liftA, liftT, OA.guards]

theorem liftA_hasF (a : OA (FSym CN RN) (CSym CN RN) (RSym RN)) : (liftA a).hasF = a.hasF := by
  rcases a with B | ⟨B, k | g⟩ | ⟨R, k | g⟩ | ⟨R, k | g⟩ <;> rfl

theorem one_embedC {oc : OClause (FSym CN RN) (CSym CN RN) (RSym RN)} (h : RShape oc) :
    One (embedC oc) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro a ha j hj
    simp only [embedC, ← List.map_append, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    rw [liftA_term] at hj
    rcases ht : a'.term? with _ | t
    · rw [ht] at hj; cases hj
    · rw [ht] at hj
      simp only [Option.map_some, Option.some.injEq, liftT_z] at hj
      subst hj
      exact h.zero a' ha' j ht
  · rintro ⟨g, hg, hg0⟩ a ha
    simp only [embedC, List.mem_map] at hg ha
    obtain ⟨g', hg', rfl⟩ := hg
    obtain ⟨a', ha', rfl⟩ := ha
    rw [liftA_hasF]
    exact h.noF ⟨g', hg', liftA_guards.1 hg0⟩ a' ha'

variable (intro : Concept CN RN → Bool)

theorem trG_rshape (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN)) :
    ∀ oc ∈ trG intro O rs X, RShape oc := by
  intro oc h0
  have hg := trG_guarded (intro := intro) (O := O) (rs := rs) (X := X) oc h0
  rcases List.mem_append.1 h0 with h0 | h0
  · exact tr_rshape intro O rs oc h0
  · have hs : Sh oc := by
      obtain ⟨ax, -, h⟩ := List.mem_flatMap.1 h0
      cases ax with
      | atLeast n A r C =>
        rcases List.mem_append.1 h with h | h
        · exact defs_sh intro A oc h
        · exact defs_sh intro C oc h
      | atMost n A r C =>
        rcases List.mem_append.1 h with h | h
        · exact defs_sh intro A oc h
        · exact defs_sh intro C oc h
      | atLeastRec n r C A =>
        rcases List.mem_append.1 h with h | h
        · exact defs_sh intro A oc h
        · exact defs_sh intro C oc h
      | func r => simp [axDefs] at h
    exact ⟨hg, hs.1, hs.2.1, hs.2.2⟩

/-- The counted roles of a list of number restrictions. -/
theorem mem_cntS {s : Src CN RN Ind} {R : RSym RN} :
    R ∈ cntS s ↔ ∃ ax ∈ s.X, (∃ n A r C, ax = .atMost n A r C ∧ R = rsym r) ∨
      (∃ n r C A, ax = .atLeastRec n r C A ∧ R = rsym r) ∨ (∃ r, ax = .func r ∧ R = rsym r) := by
  simp only [cntS, List.mem_filterMap]
  constructor
  · rintro ⟨ax, hax, hR⟩
    refine ⟨ax, hax, ?_⟩
    cases ax with
    | atLeast => simp at hR
    | atMost n A r C => simp at hR; exact Or.inl ⟨n, A, r, C, rfl, hR.symm⟩
    | atLeastRec n r C A => simp at hR; exact Or.inr (Or.inl ⟨n, r, C, A, rfl, hR.symm⟩)
    | func r => simp at hR; exact Or.inr (Or.inr ⟨r, rfl, hR.symm⟩)
  · rintro ⟨ax, hax, ⟨n, A, r, C, rfl, rfl⟩ | ⟨n, r, C, A, rfl, rfl⟩ | ⟨r, rfl, rfl⟩⟩ <;>
      exact ⟨_, hax, rfl⟩

/-- **The guards of KM's clauses with several neighbours are counted
roles.** -/
theorem hcnt_trQG (s : Src CN RN Ind) (rs : List RN) :
    ∀ oc ∈ trQG intro s.O rs s.X, ¬ One oc → ∀ g ∈ oc.body,
      (∀ R j, g = .out R (.z j) → R ∈ cntS s) ∧ (∀ R j, g = .inn R (.z j) → rinv R ∈ cntS s) := by
  intro oc hoc hno g hg
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc', h', rfl⟩ := List.mem_map.1 h
    exact absurd (one_embedC (trG_rshape intro s.O rs s.X oc' h')) hno
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
    have hax : s.X.get k ∈ s.X := List.get_mem _ _
    generalize s.X.get k = ax at hk hax
    cases ax with
    | atLeast n A r C =>
      have hb : oc.body = [.cx (qn A)] := by
        simp only [cardClG, atLeastCl, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with ⟨i, -, rfl | rfl⟩ | ⟨p, -, rfl⟩ <;> rfl
      rw [hb, List.mem_singleton] at hg
      subst hg
      exact ⟨fun R j h => (by cases h), fun R j h => (by cases h)⟩
    | atMost n A r C =>
      simp only [cardClG, List.mem_singleton] at hk
      subst hk
      simp only [atMostCl, List.mem_cons] at hg
      refine ⟨fun R j hgR => ?_, fun R j hgR => ?_⟩
      · subst hgR
        rcases hg with hg | hg
        · cases hg
        · obtain ⟨i, hi⟩ := mem_succBody.1 hg
          rcases hi with hi | hi <;> cases hi
          exact mem_cntS.2 ⟨_, hax, Or.inl ⟨n, A, r, C, rfl, rfl⟩⟩
      · subst hgR
        rcases hg with hg | hg
        · cases hg
        · obtain ⟨i, hi⟩ := mem_succBody.1 hg
          rcases hi with hi | hi <;> cases hi
    | atLeastRec n r C A =>
      simp only [cardClG, List.mem_singleton] at hk
      subst hk
      simp only [FrontCard.atLeastRec] at hg
      refine ⟨fun R j hgR => ?_, fun R j hgR => ?_⟩
      · subst hgR
        obtain ⟨i, hi⟩ := mem_succBody.1 hg
        rcases hi with hi | hi <;> cases hi
        exact mem_cntS.2 ⟨_, hax, Or.inr (Or.inl ⟨n, r, C, A, rfl, rfl⟩)⟩
      · subst hgR
        obtain ⟨i, hi⟩ := mem_succBody.1 hg
        rcases hi with hi | hi <;> cases hi
    | func r =>
      simp only [cardClG, List.mem_singleton] at hk
      subst hk
      simp only [functionalCl, List.mem_cons, List.not_mem_nil, or_false] at hg
      refine ⟨fun R j hgR => ?_, fun R j hgR => ?_⟩
      · subst hgR
        rcases hg with hg | hg <;> cases hg <;>
          exact mem_cntS.2 ⟨_, hax, Or.inr (Or.inr ⟨r, rfl, rfl⟩)⟩
      · subst hgR
        rcases hg with hg | hg <;> cases hg

/-- **`RealEOK.nn` for KM's clauses from the test**: only the run invariant
on the anonymous elements' ground role atoms is left. -/
theorem nn_trQG {E : Type} {nom : Ind → CN}
    {s : Src CN RN Ind} (hN : noNN nom s = true) (rs : List RN)
    {r : RealE (FQ CN RN) (CSym CN RN) (RSym RN) Ind E}
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → Reach nom s R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → Reach nom s (rinv R)) :
    ∀ oc ∈ trQG intro s.O rs s.X, ¬ One oc → ∀ g ∈ oc.body, ∀ n o, (∀ o', n ≠ r.ind o') →
      (∀ R j, g = .out R (.z j) → ¬ r.V n (.ri R o)) ∧
        (∀ R j, g = .inn R (.z j) → ¬ r.V n (.ro R o)) :=
  nn_of_noNN hN hro hri (hcnt_trQG intro s rs)

theorem eshape_embedC {oc : OClause (FSym CN RN) (CSym CN RN) (RSym RN)} (h : RShape oc) :
    EShape (embedC oc) := by
  refine ⟨?_, ?_, fun q hq => by simp [embedC] at hq, ?_⟩
  · intro a ha
    simp only [embedC, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    rw [liftA_hasF]; exact h.guarded.1 a' ha'
  · intro a ha j hj
    simp only [embedC, ← List.map_append, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    rw [liftA_term] at hj
    rcases ht : a'.term? with _ | t
    · rw [ht] at hj; cases hj
    · rw [ht] at hj
      simp only [Option.map_some, Option.some.injEq, liftT_z] at hj
      subst hj
      obtain ⟨g, hg, hgj⟩ := h.guarded.2 a' ha' j ht
      exact ⟨liftA g, List.mem_map.2 ⟨g, hg, rfl⟩, liftA_guards.2 hgj⟩
  · intro a ha b hb j hja hjb
    simp only [embedC, List.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hz : ∀ x ∈ oc.body, x.guards j → j = 0 := by
      intro x hx hxj
      rcases guards_cases hxj with ⟨R, rfl⟩ | ⟨R, rfl⟩
      · exact h.zero _ (List.mem_append_left _ hx) j rfl
      · exact h.zero _ (List.mem_append_left _ hx) j rfl
    have h0 := hz a' ha' (liftA_guards.1 hja); subst h0
    rw [h.oneRole a' ha' b' hb' (liftA_guards.1 hja) (liftA_guards.1 hjb)]

theorem eshape_succ {q C : CSym CN RN} {R : RSym RN} {n : ℕ}
    {body : List (OA (FQ CN RN) (CSym CN RN) (RSym RN))}
    (hbody : ∀ a ∈ body, a = OA.cx q ∨ a ∈ (succBody C R n : List (OA (FQ CN RN) (CSym CN RN) (RSym RN))))
    {head : List (OA (FQ CN RN) (CSym CN RN) (RSym RN))} (hhead : ∀ a ∈ head, ∃ B, a = .cx B)
    {heq : List (OT (FQ CN RN) × OT (FQ CN RN))}
    (hheq : ∀ q ∈ heq, ∃ i j : Fin n, q = (.z i, .z j))
    (hsb : ∀ a ∈ (succBody C R n : List (OA (FQ CN RN) (CSym CN RN) (RSym RN))), a ∈ body) :
    EShape (⟨body, head, heq, []⟩ : OClauseE (FQ CN RN) (CSym CN RN) (RSym RN)) := by
  have hg : ∀ i : Fin n, ∃ g ∈ body, g.guards i.val := fun i =>
    ⟨.out R (.z i.val), hsb _ (mem_succBody.2 ⟨i, Or.inl rfl⟩), rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases hbody a ha with rfl | ha'
    · rfl
    · obtain ⟨i, hi | hi⟩ := mem_succBody.1 ha' <;> subst hi <;> rfl
  · intro a ha j hj
    rcases List.mem_append.1 ha with ha | ha
    · rcases hbody a ha with rfl | ha'
      · cases hj
      · obtain ⟨i, hi | hi⟩ := mem_succBody.1 ha' <;> subst hi <;>
          simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj <;> subst hj <;> exact hg i
    · obtain ⟨B, rfl⟩ := hhead a ha; cases hj
  · intro q hq j hj
    simp only [List.append_nil] at hq
    obtain ⟨i, k, rfl⟩ := hheq q hq
    rcases hj with hj | hj <;> simp only [OT.z.injEq] at hj <;> subst hj
    · exact hg i
    · exact hg k
  · intro a ha b hb j hja hjb
    rcases hbody a ha with rfl | ha'
    · exact hja.elim
    rcases hbody b hb with rfl | hb'
    · exact hjb.elim
    obtain ⟨i, hi | hi⟩ := mem_succBody.1 ha' <;> subst hi
    · obtain ⟨k, hk | hk⟩ := mem_succBody.1 hb' <;> subst hk
      · simp only [OA.guards] at hja hjb; rw [hja, hjb]
      · exact hjb.elim
    · exact hja.elim

/-- **Every clause of KM's clausification has `EShape`**, so
`redirectE_model` applies to it. -/
theorem eshape_trQG (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN)) :
    ∀ oc ∈ trQG intro O rs X, EShape oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc', h', rfl⟩ := List.mem_map.1 h
    exact eshape_embedC (trG_rshape intro O rs X oc' h')
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
    generalize X.get k = ax at hk
    cases ax with
    | atLeast n A r C =>
      simp only [cardClG, atLeastCl, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false] at hk
      have hu : ∀ a : OA (FQ CN RN) (CSym CN RN) (RSym RN), (∀ j, a.term? ≠ some (.z j)) →
          EShape (⟨[.cx (qn A)], [a], [], []⟩ : OClauseE (FQ CN RN) (CSym CN RN) (RSym RN)) := by
        intro a ha
        refine ⟨fun x hx => by simp at hx; subst hx; rfl, fun x hx j hj => ?_,
          fun q hq => by simp at hq, fun x hx y hy j hxj => ?_⟩
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl
          · cases hj
          · exact absurd hj (ha j)
        · simp at hx; subst hx; exact hxj.elim
      rcases hk with ⟨i, -, rfl | rfl⟩ | ⟨p, -, rfl⟩
      · exact hu _ (fun j h => by cases h)
      · exact hu _ (fun j h => by cases h)
      · refine ⟨fun x hx => by simp at hx; subst hx; rfl, fun x hx j hj => ?_,
          fun q hq j hj => ?_, fun x hx y hy j hxj => ?_⟩
        · simp at hx; subst hx; cases hj
        · simp at hq; subst hq; rcases hj with hj | hj <;> cases hj
        · simp at hx; subst hx; exact hxj.elim
    | atMost n A r C =>
      simp only [cardClG, List.mem_singleton] at hk
      subst hk
      refine eshape_succ (q := qn A) (C := qn C) (R := rsym r) (n := n + 1) (fun a ha => ?_)
        (fun a ha => by simp at ha) (fun q hq => ?_) (fun a ha => List.mem_cons_of_mem _ ha)
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr ha
      · simp only [zEqs, List.mem_map] at hq
        obtain ⟨p, -, rfl⟩ := hq
        exact ⟨p.1, p.2, rfl⟩
    | atLeastRec n r C A =>
      simp only [cardClG, List.mem_singleton] at hk
      subst hk
      refine eshape_succ (q := qn A) (C := qn C) (R := rsym r) (n := n) (fun a ha => Or.inr ha)
        (fun a ha => by simp at ha; exact ⟨_, ha⟩) (fun q hq => ?_) (fun a ha => ha)
      simp only [zEqs, List.mem_map] at hq
      obtain ⟨p, -, rfl⟩ := hq
      exact ⟨p.1, p.2, rfl⟩
    | func r =>
      simp only [cardClG, List.mem_singleton] at hk
      subst hk
      refine ⟨fun x hx => ?_, fun x hx j hj => ?_, fun q hq j hj => ?_, fun x hx y hy j hxj hyj => ?_⟩
      · simp only [functionalCl, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl
      · simp only [functionalCl, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj <;>
          subst hj
        · exact ⟨.out (rsym r) (.z 0), by simp [functionalCl], rfl⟩
        · exact ⟨.out (rsym r) (.z 1), by simp [functionalCl], rfl⟩
      · simp only [functionalCl, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        subst hq
        rcases hj with hj | hj <;> simp only [OT.z.injEq] at hj <;> subst hj
        · exact ⟨.out (rsym r) (.z 0), by simp [functionalCl], rfl⟩
        · exact ⟨.out (rsym r) (.z 1), by simp [functionalCl], rfl⟩
      · simp only [functionalCl, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [OA.guards]

/-- **The model for KM's clauses of a source that passes the test.**  For
KM's clausification `trQG` of a source with `noNN`, a realisation meeting
the local obligations `RealEOK0` and the run invariant on anonymous
elements' ground role atoms (`hro`, `hri`: only along roles into a nominal)
gives a model of the clauses with equality, with the exact nominal semantics
and the ground model at the individuals: Nom is not needed. -/
theorem km_noNN_model {E : Type} {nom : Ind → CN} {nomR : Ind → CSym CN RN}
    {s : Src CN RN Ind} (hN : noNN nom s = true) (rs : List RN)
    {r : RealE (FQ CN RN) (CSym CN RN) (RSym RN) Ind E}
    (h0 : RealEOK0 (trQG intro s.O rs s.X) nomR r)
    (hro : ∀ n o R, Anon r n → r.V n (.ro R o) → Reach nom s R)
    (hri : ∀ n o R, Anon r n → r.V n (.ri R o) → Reach nom s (rinv R)) :
    ModelE r.interp (trQG intro s.O rs s.X) ∧ (∀ o e, r.interp.conc (nomR o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) :=
  let h := redirectE_model (eshape_trQG intro s.O rs s.X)
    { toRealEOK0 := h0, nn := nn_trQG intro hN rs hro hri }
  ⟨h.1, h.2.1, h.2.2.1⟩

end Clauses

/-! ## Non-vacuity -/

namespace NV

inductive C3 | lens | camera | sigmaN | ev
  deriving DecidableEq
inductive R3 | manuf | hasEV | r
  deriving DecidableEq
inductive I3 | sigma | l1 | o
  deriving DecidableEq

def nomN : I3 → C3
  | .sigma => .sigmaN
  | .l1 => .lens
  | .o => .sigmaN

/-- Shaped like ore_ont_16708: `Lens ⊑ ∃manuf.{sigma}` (a `hasValue`),
`Camera ⊑ ≤ 1 hasEV.ExposureValue`, `Camera ⊑ ≥ 1 hasEV.ExposureValue`,
`Lens(l1)`, `manuf(l1, sigma)`. -/
def pass : Src C3 R3 I3 where
  O := [.sub (.atom .lens) (.ex (.name .manuf) (.atom .sigmaN))]
  X := [.atMost 1 (.atom .camera) (.name .hasEV) (.atom .ev),
    .atLeast 1 (.atom .camera) (.name .hasEV) (.atom .ev)]
  Rb := ⟨[], []⟩
  Ab := ⟨[(.atom .lens, .l1)], [(.name .manuf, .l1, .sigma)]⟩
  S := [.sigma]
  negs := []
  diffs := []

theorem nv_pass : noNN nomN pass = true := by decide

/-- The probe `nn2` of section 4.72 reduced (`min/m3`): `A ⊑ ∃r.{o}`,
`{o} ⊑ ≤ 2 r⁻.A`. -/
def fail : Src C3 R3 I3 where
  O := [.sub (.atom .lens) (.ex (.name .r) (.atom .sigmaN))]
  X := [.atMost 2 (.atom .sigmaN) (.inv .r) (.atom .lens)]
  Rb := ⟨[], []⟩
  Ab := ⟨[], []⟩
  S := [.o]
  negs := []
  diffs := []

theorem nv_fail : noNN nomN fail = false := by decide

/-- The filler role lifted by a role inclusion into the inverse of a
functional role: `Lens ⊑ ∃manuf.{sigma}`, `manuf ⊑ hasEV⁻`,
`Functional(hasEV)`. -/
def failSub : Src C3 R3 I3 where
  O := [.sub (.atom .lens) (.ex (.name .manuf) (.atom .sigmaN))]
  X := [.func (.name .hasEV)]
  Rb := ⟨[(.inl .manuf, .inr .hasEV)], []⟩
  Ab := ⟨[], []⟩
  S := [.sigma]
  negs := []
  diffs := []

theorem nv_fail_sub : noNN nomN failSub = false := by decide

/-- The soundness statement is non-vacuous on `pass`: the filler role
`manuf` is reachable, the counted role `hasEV` is not the inverse of a
reachable role. -/
theorem nv_reach : Reach nomN pass (.inl .manuf) ∧ ¬ Reach nomN pass (rinv (.inl .hasEV)) := by
  refine ⟨⟨.inl .manuf, by simp [occS, pass, axOcc, gocc, cardOcc, cocc, isNom, nomN, rsym],
    Relation.ReflTransGen.refl⟩, ?_⟩
  exact (noNN_sound nv_pass).2 (.inl .hasEV) (by simp [cntS, pass, rsym])

/-! ### A joint witness for `km_noNN_model`

The source `Lens(l1)` as `(∃manuf.{sigma})(l1)` (a positive nominal filler)
with `Functional(hasEV)`; KM's clauses are the functionality clause.  The
realisation has the anonymous element `none` carrying the ground role atom
`manuf(x, sigma)` (an edge into the nominal) and the individuals `some o`. -/

def nomJ : I3 → C3
  | .sigma => .sigmaN
  | .l1 => .camera
  | .o => .ev

def joint : Src C3 R3 I3 where
  O := []
  X := [.func (.name .hasEV)]
  Rb := ⟨[], []⟩
  Ab := ⟨[(.ex (.name .manuf) (.atom .sigmaN), .l1)], []⟩
  S := [.sigma]
  negs := []
  diffs := []

theorem nv_joint : noNN nomJ joint = true := by decide

abbrev introJ : Concept C3 R3 → Bool := fun _ => false

theorem trQG_joint :
    FrontQG.trQG introJ joint.O [] joint.X = [FrontCard.functionalCl (.inl .hasEV)] := by
  simp [FrontQG.trQG, FrontQG.trG, Front.tr, FrontQG.cardG, FrontQG.cardClG, FrontQG.axDefs, joint,
    rsym, List.finRange_succ]

def nomRJ (o : I3) : CSym C3 R3 := .inl (nomJ o)

def VJ : Option I3 → XA (FrontQ.FQ C3 R3) (CSym C3 R3) (RSym R3) I3 → Prop
  | _, .g B p => B = nomRJ p
  | some p, .l (.cx B) => B = nomRJ p
  | none, .ro R p => R = .inl .manuf ∧ p = .sigma
  | _, _ => False

def rJ : RealE (FrontQ.FQ C3 R3) (CSym C3 R3) (RSym R3) I3 (Option I3) where
  V := VJ
  nx _ i := .f i
  next _ _ := none
  par e := e
  ind := some
  gc B o := B = nomRJ o
  gr _ _ _ := False

theorem nomRJ_inj {p p' : I3} (h : nomRJ p = nomRJ p') : p = p' := by
  cases p <;> cases p' <;> simp_all [nomRJ, nomJ]

theorem hasF_J (e : Option I3) (i : FrontQ.FQ C3 R3) : ¬ HasF (rJ.V e) i := by
  rintro ⟨a, ha, hv⟩
  rcases a with B | ⟨B, _ | j⟩ | ⟨R, _ | j⟩ | ⟨R, _ | j⟩ <;> rcases e with _ | p
  · simp [rJ, VJ] at hv
  · simp [LA.isF] at ha
  all_goals simp [rJ, VJ] at hv

theorem h0J : RealEOK0 (FrontQG.trQG introJ joint.O [] joint.X) nomRJ rJ where
  gnd e B o := by rcases e with _ | o' <;> simp [rJ, VJ]
  rootC o B := by simp [rJ, VJ]
  rootRo o R o' := by simp [rJ, VJ]
  rootRi o R o' := by simp [rJ, VJ]
  childNR e i o _ := by simp [rJ]
  rep e i j h := by simp only [rJ] at h ⊢
  parOK e i _ hf := absurd hf (hasF_J e i)
  yOK e i h := by simp [rJ] at h
  ifc e i _ hf := absurd hf (hasF_J e i)
  nomExact o o' := by
    simp only [rJ]
    exact ⟨fun h => by rw [nomRJ_inj h], fun h => by rw [Option.some.inj h]⟩
  nonRoot e he o := by
    rcases e with _ | o'
    · simp [rJ, VJ]
    · exact absurd rfl (he o')
  loc e oc hoc σ _ hb := by
    rw [trQG_joint, List.mem_singleton] at hoc
    subst hoc
    exfalso
    have := hb (.out (.inl .hasEV) (.z 0)) (by simp [FrontCard.functionalCl])
    simp only [RealE.inst, RealE.tgt] at this
    rcases hσ : σ 0 with _ | j | o <;> rw [hσ] at this <;> rcases e with _ | o' <;>
      simp [atO, rJ, VJ] at this
  inv e oc hoc hone o _ := by
    rw [trQG_joint, List.mem_singleton] at hoc
    subst hoc
    exact absurd hone.heq (by simp [FrontCard.functionalCl])

/-- **Non-vacuity of `km_noNN_model`**: every hypothesis holds on `joint`
with an anonymous element pointing into the nominal. -/
theorem nv_km_noNN_model :
    ModelE rJ.interp (FrontQG.trQG introJ joint.O [] joint.X) ∧
      (∀ o e, rJ.interp.conc (nomRJ o) e ↔ e = rJ.ind o) ∧
      Anon rJ none ∧ rJ.V none (.ro (.inl .manuf) .sigma) := by
  have hro : ∀ n o R, Anon rJ n → rJ.V n (.ro R o) → Reach nomJ joint R := by
    intro n o R _ hv
    rcases n with _ | o'
    · simp only [rJ, VJ] at hv
      obtain ⟨rfl, -⟩ := hv
      exact ⟨.inl .manuf, by simp [occS, joint, gocc, isNom, nomJ, rsym],
        Relation.ReflTransGen.refl⟩
    · simp [rJ, VJ] at hv
  have hri : ∀ n o R, Anon rJ n → rJ.V n (.ri R o) → Reach nomJ joint (rinv R) := by
    intro n o R _ hv
    rcases n with _ | o' <;> simp [rJ, VJ] at hv
  obtain ⟨hm, hn, -⟩ := km_noNN_model introJ nv_joint [] h0J hro hri
  exact ⟨hm, hn, fun o h => by simp [rJ] at h, by simp [rJ, VJ]⟩

end NV

end ContextCalculus.CBAlg.NomCount
