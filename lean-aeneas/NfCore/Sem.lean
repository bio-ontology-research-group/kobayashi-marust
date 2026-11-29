import ContextCalculus.ELCommonSourceRecognizerCopy

/-!
# What the normal forms of `nfcore` mean (no Rust here)

The recogniser copy reads each source clause as a `ParsedItem`
(`classifyClause`). `Emit A it d` says which normal forms `nfcore::nf_emit`
appends for the item `it` (`d`, an `Ab` of lists in the column order of
the Rust vectors): the direct normal forms, the conjunction chains (operands
in any order, auxiliary concepts `A prefix`), and for an existential half its
row in `roles` or `fills`. `PairOK` is what `nfcore::nf_pair` establishes
when it answers. `ont` is the EL ontology read off the lists.

`sem_models`: every EL model (`⊤ = 0`, `⊥ = 1`) of `ont` gives a source
model (same concepts and roles, the Skolem functions chosen) of the items;
`sem_interp`: every source model of the items gives an EL model of `ont`
(`interpOf`: `⊤`, `⊥`, the auxiliary concepts read as their conjunctions).
Hypotheses: `A` injective with values at least 2, and every concept of the
items `Named` (at least 2 and no auxiliary value).
-/

namespace NfCore

open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy

abbrev Cl := ELCompletion.Clause Nat Nat
abbrev T3 := Nat × Nat × Nat

/-- The NF2 chain of a conjunction: `pre` the operands so far, `acc` the
concept standing for them, `rest` the remaining operands. -/
def chainGo (A : List Nat → Nat) : List Nat → Nat → List Nat → Nat → List T3
  | _, _, [], _ => []
  | _, acc, [b], t => [(acc, b, t)]
  | pre, acc, b :: c :: tl, t =>
      (acc, b, A (pre ++ [b])) :: chainGo A (pre ++ [b]) (A (pre ++ [b])) (c :: tl) t

/-- The NF2 chain `p0 ⊓ p1 ⊑ q2, q2 ⊓ p2 ⊑ q3, …, ⊑ t`. -/
def chain (A : List Nat → Nat) (p : List Nat) (t : Nat) : List T3 :=
  match p with
  | [] => []
  | p0 :: tl => chainGo A [p0] p0 tl t

/-- The lists of `nfcore::NfOut` that `nf_emit` writes. -/
structure Ab where
  nf1 : List (Nat × Nat) := []
  nf2 : List T3 := []
  nf4 : List T3 := []
  nf5 : List Nat := []
  nf6 : List (Nat × Nat) := []
  nf7 : List T3 := []
  refl : List Nat := []
  roles : List T3 := []
  fills : List T3 := []

def Ab.app (x y : Ab) : Ab :=
  ⟨x.nf1 ++ y.nf1, x.nf2 ++ y.nf2, x.nf4 ++ y.nf4, x.nf5 ++ y.nf5, x.nf6 ++ y.nf6,
    x.nf7 ++ y.nf7, x.refl ++ y.refl, x.roles ++ y.roles, x.fills ++ y.fills⟩

def Ab.sum : List Ab → Ab
  | [] => {}
  | d :: ds => Ab.app d (Ab.sum ds)

/-- The normal forms `nf_emit` appends for one item. -/
def Emit (A : List Nat → Nat) : ParsedItem → Ab → Prop
  | .topCand a, d => d = { nf1 := [(0, a)] }
  | .reflexive r, d => d = { refl := [r] }
  | .nf5 a, d => d = { nf5 := [a] }
  | .nf2Bottom a b, d => ∃ p, p.Perm [a, b] ∧ d = { nf2 := chain A p 1 }
  | .naryConjBottom a1 a2 a3 rest, d =>
      ∃ p, p.Perm (a1 :: a2 :: a3 :: rest) ∧ d = { nf2 := chain A p 1 }
  | .nf1 a b, d => d = { nf1 := [(a, b)] }
  | .nf2 a b c, d => d = { nf2 := [(a, b, c)] }
  | .naryConj a1 a2 a3 rest t, d =>
      ∃ p, p.Perm (a1 :: a2 :: a3 :: rest) ∧ d = { nf2 := chain A p t }
  | .nf4Top r c, d => d = { nf4 := [(r, 0, c)] }
  | .nf4 r b c, d => d = { nf4 := [(r, b, c)] }
  | .nf3Filler a b f, d => d = { fills := [(f, a, b)] }
  | .nf3Role a r f, d => d = { roles := [(f, a, r)] }
  | .nf6 r s, d => d = { nf6 := [(r, s)] }
  | .nf7 r s t, d => d = { nf7 := [(r, s, t)] }

/-- What `nf_pair` establishes when it answers (`nf3` and the NF5 axioms
`nf5p` it appends). -/
structure PairOK (roles fills nf3 : List T3) (nf5p : List Nat) : Prop where
  runiq : ∀ {f a r a' r'}, (f, a, r) ∈ roles → (f, a', r') ∈ roles → a = a' ∧ r = r'
  funiq : ∀ {f a b a' b'}, (f, a, b) ∈ fills → (f, a', b') ∈ fills → b = b'
  fhas : ∀ {f a b}, (f, a, b) ∈ fills → ∃ r, (f, a, r) ∈ roles
  emit : ∀ {f a r}, (f, a, r) ∈ roles →
    (∃ b, (f, a, b) ∈ fills ∧ (b = 1 → a ∈ nf5p) ∧ (b ≠ 1 → (a, r, b) ∈ nf3)) ∨
    ((∀ a' b', (f, a', b') ∉ fills) ∧ (a, r, 0) ∈ nf3)
  snd3 : ∀ {a r b}, (a, r, b) ∈ nf3 → ∃ f, (f, a, r) ∈ roles ∧ ((f, a, b) ∈ fills ∨ b = 0)
  snd5 : ∀ {a}, a ∈ nf5p → ∃ f r, (f, a, r) ∈ roles ∧ (f, a, 1) ∈ fills

/-- The EL ontology of the lists (`⊤ = 0`, `⊥ = 1`). -/
def ont (d : Ab) (nf3 : List T3) (nf5p : List Nat) : List Cl :=
  d.nf1.map (fun x => .nf1 x.1 x.2) ++ d.nf2.map (fun x => .nf2 x.1 x.2.1 x.2.2) ++
  nf3.map (fun x => .nf3 x.1 x.2.1 x.2.2) ++ d.nf4.map (fun x => .nf4 x.1 x.2.1 x.2.2) ++
  (d.nf5 ++ nf5p).map .nf5 ++ d.nf6.map (fun x => .nf6 x.1 x.2) ++
  d.nf7.map (fun x => .nf7 x.1 x.2.1 x.2.2) ++ d.refl.map .reflexive

/-- A source concept: not `⊤`, `⊥` or an auxiliary concept. -/
def Named (A : List Nat → Nat) (c : Nat) : Prop := 2 ≤ c ∧ ∀ p, A p ≠ c

/-! ### Membership in the sums -/

theorem mem_sum_iff {ds : List Ab} {sel : Ab → List α}
    (hsel : ∀ x y, sel (Ab.app x y) = sel x ++ sel y) (hnil : sel {} = []) {z : α} :
    z ∈ sel (Ab.sum ds) ↔ ∃ d ∈ ds, z ∈ sel d := by
  induction ds with
  | nil => simp [Ab.sum, hnil]
  | cons d ds ih => simp [Ab.sum, hsel, ih]

/-- Every member of a list of the sum comes from one item's emission. -/
theorem of_mem_sum {A : List Nat → Nat} {ps : List (ParsedItem × Ab)}
    (hE : ∀ q ∈ ps, Emit A q.1 q.2) {sel : Ab → List α}
    (hsel : ∀ x y, sel (Ab.app x y) = sel x ++ sel y) (hnil : sel {} = []) {z : α}
    (hz : z ∈ sel (Ab.sum (ps.map Prod.snd))) :
    ∃ it ∈ ps.map Prod.fst, ∃ d, Emit A it d ∧ z ∈ sel d := by
  obtain ⟨d, hd, hz⟩ := (mem_sum_iff hsel hnil).mp hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  exact ⟨q.1, List.mem_map_of_mem hq, q.2, hE q hq, hz⟩

/-- Every item's emission is part of the sum. -/
theorem mem_sum_of {A : List Nat → Nat} {ps : List (ParsedItem × Ab)}
    (hE : ∀ q ∈ ps, Emit A q.1 q.2) {sel : Ab → List α}
    (hsel : ∀ x y, sel (Ab.app x y) = sel x ++ sel y) (hnil : sel {} = [])
    {it : ParsedItem} (hit : it ∈ ps.map Prod.fst) :
    ∃ d, Emit A it d ∧ ∀ z ∈ sel d, z ∈ sel (Ab.sum (ps.map Prod.snd)) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  exact ⟨q.2, hE q hq, fun z hz =>
    (mem_sum_iff hsel hnil).mpr ⟨q.2, List.mem_map_of_mem hq, hz⟩⟩

/-! ### Chains -/

open ELCompletion in
/-- In an EL model of the chain, the conjunction of the operands implies the
target. -/
theorem chainGo_holds {D : Type} {A : List Nat → Nat}
    (I : Interp D Nat Nat 0 1) (S : List T3)
    (hS : ∀ z ∈ S, ∀ x, I.concept z.1 x → I.concept z.2.1 x → I.concept z.2.2 x) :
    ∀ (rest pre : List Nat) (acc t : Nat) (x : D), rest ≠ [] →
      (∀ z ∈ chainGo A pre acc rest t, z ∈ S) → I.concept acc x →
      (∀ d ∈ rest, I.concept d x) → I.concept t x
  | [], _, _, _, _, h, _, _, _ => (h rfl).elim
  | [b], pre, acc, t, x, _, hc, ha, hr => by
      exact hS _ (hc (acc, b, t) (by simp [chainGo])) x ha (hr b (by simp))
  | b :: c :: tl, pre, acc, t, x, _, hc, ha, hr => by
      have h1 := hS _ (hc (acc, b, A (pre ++ [b])) (by simp [chainGo])) x ha (hr b (by simp))
      exact chainGo_holds I S hS (c :: tl) (pre ++ [b]) _ t x (by simp)
        (fun z hz => hc z (by simp [chainGo]; exact Or.inr hz)) h1
        (fun d hd => hr d (List.mem_cons_of_mem _ hd))

open ELCompletion in
theorem chain_holds {D : Type} {A : List Nat → Nat}
    (I : Interp D Nat Nat 0 1) (S : List T3)
    (hS : ∀ z ∈ S, ∀ x, I.concept z.1 x → I.concept z.2.1 x → I.concept z.2.2 x)
    (p : List Nat) (hp : 2 ≤ p.length) (t : Nat) (x : D)
    (hc : ∀ z ∈ chain A p t, z ∈ S) (hx : ∀ d ∈ p, I.concept d x) : I.concept t x := by
  match p, hp with
  | p0 :: b :: tl, _ =>
      exact chainGo_holds I S hS (b :: tl) [p0] p0 t x (by simp) hc (hx p0 (by simp))
        (fun d hd => hx d (List.mem_cons_of_mem _ hd))

/-! ### The EL reading of a source model -/

open Classical in
/-- The EL interpretation of a source model: `⊤`, `⊥`, the auxiliary
concept `A p` as the conjunction of `p`, every other concept as in `M`. -/
noncomputable def interpOf {D : Type} (A : List Nat → Nat) (M : TModel D) :
    ELCompletion.Interp D Nat Nat 0 1 where
  concept c x :=
    if c = 0 then True else if c = 1 then False else
    if h : ∃ p, A p = c then ∀ d ∈ Classical.choose h, M.conc d x else M.conc c x
  role := M.rol
  top_true := by intro x; simp
  bottom_false := by intro x; simp

theorem interp_named {D : Type} {A : List Nat → Nat} {M : TModel D} {c : Nat}
    (hc : Named A c) (x : D) : (interpOf A M).concept c x ↔ M.conc c x := by
  have h0 : c ≠ 0 := by have := hc.1; omega
  have h1 : c ≠ 1 := by have := hc.1; omega
  have hn : ¬ ∃ p, A p = c := fun ⟨p, hp⟩ => hc.2 p hp
  simp [interpOf, h0, h1, hn]

theorem interp_aux {D : Type} {A : List Nat → Nat} {M : TModel D}
    (hA : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p) (p : List Nat) (x : D) :
    (interpOf A M).concept (A p) x ↔ ∀ d ∈ p, M.conc d x := by
  have h0 : A p ≠ 0 := by have := hA2 p; omega
  have h1 : A p ≠ 1 := by have := hA2 p; omega
  have he : ∃ q, A q = A p := ⟨p, rfl⟩
  have hq : Classical.choose he = p := hA (Classical.choose_spec he)
  simp only [interpOf, h0, h1, if_false, dif_pos he, hq]

theorem interp_top {D : Type} {A : List Nat → Nat} {M : TModel D} (x : D) :
    (interpOf A M).concept 0 x := (interpOf A M).top_true x

/-- Every clause of a chain holds in `interpOf A M` when the operands are
named and their conjunction implies the target there. -/
theorem chainGo_valid {D : Type} {A : List Nat → Nat} {M : TModel D}
    (hA : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p) (t : Nat) :
    ∀ (rest pre : List Nat) (acc : Nat),
      (∀ x, (interpOf A M).concept acc x ↔ ∀ d ∈ pre, M.conc d x) →
      (∀ d ∈ rest, Named A d) →
      (∀ x, (∀ d ∈ pre ++ rest, M.conc d x) → (interpOf A M).concept t x) →
      ∀ z ∈ chainGo A pre acc rest t, ∀ x,
        (interpOf A M).concept z.1 x → (interpOf A M).concept z.2.1 x →
        (interpOf A M).concept z.2.2 x
  | [], _, _, _, _, _ => by simp [chainGo]
  | [b], pre, acc, hacc, hn, ht => by
      intro z hz x h1 h2
      simp [chainGo] at hz; subst hz
      apply ht x
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact (hacc x).mp h1 d hd
      · simp at hd; subst hd; exact (interp_named (hn d (by simp)) x).mp h2
  | b :: c :: tl, pre, acc, hacc, hn, ht => by
      intro z hz x h1 h2
      simp only [chainGo, List.mem_cons] at hz
      rcases hz with rfl | hz
      · simp only
        rw [interp_aux hA hA2]
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact (hacc x).mp h1 d hd
        · simp at hd; subst hd; exact (interp_named (hn d (by simp)) x).mp h2
      · exact chainGo_valid hA hA2 t (c :: tl) (pre ++ [b]) _ (fun x => interp_aux hA hA2 _ x)
          (fun d hd => hn d (List.mem_cons_of_mem _ hd))
          (fun x h => ht x (fun d hd => h d (by simpa using hd))) z hz x h1 h2

theorem chain_valid {D : Type} {A : List Nat → Nat} {M : TModel D}
    (hA : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p) (p : List Nat) (t : Nat)
    (hn : ∀ d ∈ p, Named A d)
    (ht : ∀ x, (∀ d ∈ p, M.conc d x) → (interpOf A M).concept t x) :
    ∀ z ∈ chain A p t, ∀ x,
      (interpOf A M).concept z.1 x → (interpOf A M).concept z.2.1 x →
      (interpOf A M).concept z.2.2 x := by
  match p with
  | [] => simp [chain]
  | p0 :: tl =>
      exact chainGo_valid hA hA2 t tl [p0] p0
        (fun x => by
          rw [interp_named (hn p0 (by simp))]
          simp)
        (fun d hd => hn d (List.mem_cons_of_mem _ hd)) (fun x h => ht x (by simpa using h))

end NfCore
