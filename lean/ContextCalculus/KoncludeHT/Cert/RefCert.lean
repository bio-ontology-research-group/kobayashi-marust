import ContextCalculus.OWLFrontend.FiniteCoverPublication

/-!
# Refutation certificates for the positive half of a published classification

Per-run certificate for the Konclude port (`docs/KONCLUDE-RUST-REFINEMENT.md`,
section 4). The positive claims of a published classification are: the
ontology is inconsistent, a class is unsatisfiable, `a ⊑ b`. Each is the
unsatisfiability of a finite set of facts (`[]`, `x ∈ A`, `x ∈ A, x ∉ B`).
A certificate is a closed tableau tree whose every step is checked by
`apply`; every step is sound for the OWL direct semantics of the *parsed
source* (`apply_sound`), so a closed tree proves the claim (`check_sound`,
`checkPos_sound`).

The calculus works on the source class expressions themselves (facts
`x ∈ C`, `x ∉ C`, edges, (in)equalities, individual names) with the TBox
internalised (`tboxCE`: every element satisfies `¬C ⊔ D` for `C ⊑ D`, …)
and the RBox and ABox applied as rules. It does not use the port's absorbed
terminology at all, so no link between the port's terminology and the
source is trusted or needed. Steps reference their premises by position in
the current fact list; the producer is not trusted.

Data facts (`dataSome`, …) are kept but no rule uses them, which is sound.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover

/-! ## Sound Boolean equality of class expressions -/

mutual
def ceq : ClassExpr → ClassExpr → Bool
  | .cls a, .cls b => a == b
  | .thing, .thing => true
  | .nothing, .nothing => true
  | .and xs, .and ys => ceqL xs ys
  | .or xs, .or ys => ceqL xs ys
  | .not x, .not y => ceq x y
  | .some r x, .some s y => r == s && ceq x y
  | .all r x, .all s y => r == s && ceq x y
  | .oneOf as, .oneOf bs => as == bs
  | .hasValue r a, .hasValue s b => r == s && a == b
  | .hasSelf r, .hasSelf s => r == s
  | .min n r x, .min m s y => n == m && r == s && ceq x y
  | .max n r x, .max m s y => n == m && r == s && ceq x y
  | .exact n r x, .exact m s y => n == m && r == s && ceq x y
  | _, _ => false
def ceqL : List ClassExpr → List ClassExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => ceq x y && ceqL xs ys
  | _, _ => false
end

mutual
theorem ceq_sound : ∀ {a b : ClassExpr}, ceq a b = true → a = b
  | .cls a, .cls b, h => by simp only [ceq, beq_iff_eq] at h; rw [h]
  | .thing, .thing, _ => rfl
  | .nothing, .nothing, _ => rfl
  | .and xs, .and ys, h => by simp only [ceq] at h; rw [ceqL_sound h]
  | .or xs, .or ys, h => by simp only [ceq] at h; rw [ceqL_sound h]
  | .not x, .not y, h => by simp only [ceq] at h; rw [ceq_sound h]
  | .some r x, .some s y, h => by
      simp only [ceq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, ceq_sound h.2]
  | .all r x, .all s y, h => by
      simp only [ceq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, ceq_sound h.2]
  | .oneOf as, .oneOf bs, h => by simp only [ceq, beq_iff_eq] at h; rw [h]
  | .hasValue r a, .hasValue s b, h => by
      simp only [ceq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .hasSelf r, .hasSelf s, h => by simp only [ceq, beq_iff_eq] at h; rw [h]
  | .min n r x, .min m s y, h => by
      simp only [ceq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, ceq_sound h.2]
  | .max n r x, .max m s y, h => by
      simp only [ceq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, ceq_sound h.2]
  | .exact n r x, .exact m s y, h => by
      simp only [ceq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, ceq_sound h.2]
theorem ceqL_sound : ∀ {a b : List ClassExpr}, ceqL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [ceqL, Bool.and_eq_true] at h; rw [ceq_sound h.1, ceqL_sound h.2]
end

/-! ## Facts and their semantics -/

inductive Fact where
  | mem (x : Nat) (c : ClassExpr) (pos : Bool)
  | edge (r : ObjProp) (x y : Nat)
  | eq (x y : Nat)
  | neq (x y : Nat)
  | ind (a : Individual) (x : Nat)
deriving Repr, Inhabited

def Fact.vars : Fact → List Nat
  | .mem x _ _ => [x]
  | .edge _ x y | .eq x y | .neq x y => [x, y]
  | .ind _ x => [x]

def Fact.rename (σ : Nat → Nat) : Fact → Fact
  | .mem x c p => .mem (σ x) c p
  | .edge r x y => .edge r (σ x) (σ y)
  | .eq x y => .eq (σ x) (σ y)
  | .neq x y => .neq (σ x) (σ y)
  | .ind a x => .ind a (σ x)

def _root_.ContextCalculus.OWL.ObjProp.invP : ObjProp → ObjProp
  | .named r => .inv r
  | .inv r => .named r
  | .top => .top
  | .bot => .bot

section Sem
variable {D : DatatypeMap} {Δ : Type} (I : Interp D Δ)

theorem prop_invP (r : ObjProp) (x y : Δ) : I.prop r.invP y x ↔ I.prop r x y := by
  cases r <;> simp [ObjProp.invP, Interp.prop]

def Fact.holds (v : Nat → Δ) : Fact → Prop
  | .mem x c true => I.ext c (v x)
  | .mem x c false => ¬ I.ext c (v x)
  | .edge r x y => I.prop r (v x) (v y)
  | .eq x y => v x = v y
  | .neq x y => v x ≠ v y
  | .ind a x => v x = I.ind a

def Sat (v : Nat → Δ) (fs : List Fact) : Prop := ∀ f ∈ fs, f.holds I v

theorem holds_congr {v w : Nat → Δ} (f : Fact) (h : ∀ z ∈ f.vars, v z = w z) :
    f.holds I v ↔ f.holds I w := by
  cases f with
  | mem x c p => cases p <;> simp_all [Fact.holds, Fact.vars]
  | edge r x y => simp_all [Fact.holds, Fact.vars]
  | eq x y => simp_all [Fact.holds, Fact.vars]
  | neq x y => simp_all [Fact.holds, Fact.vars]
  | ind a x => simp_all [Fact.holds, Fact.vars]

theorem holds_rename (σ : Nat → Nat) (v : Nat → Δ) (f : Fact) :
    (f.rename σ).holds I v ↔ f.holds I (v ∘ σ) := by
  cases f with
  | mem x c p => cases p <;> rfl
  | _ => rfl

theorem sat_append {v : Nat → Δ} {a b : List Fact} : Sat I v (a ++ b) ↔ Sat I v a ∧ Sat I v b := by
  simp only [Sat, List.mem_append]
  exact ⟨fun h => ⟨fun f hf => h f (.inl hf), fun f hf => h f (.inr hf)⟩,
    fun h f hf => hf.elim (h.1 f) (h.2 f)⟩

end Sem

/-! ## Pairs of a list -/

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairs l

theorem pairwise_iff_pairs {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R ↔ ∀ p ∈ pairs l, R p.1 p.2
  | [] => by simp [pairs]
  | a :: l => by
      rw [List.pairwise_cons, pairwise_iff_pairs]
      simp only [pairs, List.mem_append, List.mem_map]
      constructor
      · rintro ⟨h1, h2⟩ p (⟨b, hb, rfl⟩ | hp)
        · exact h1 b hb
        · exact h2 p hp
      · intro h
        exact ⟨fun b hb => h (a, b) (.inl ⟨b, hb, rfl⟩), fun p hp => h p (.inr hp)⟩

theorem exists_pair_of_not_nodup {α β : Type} (v : α → β) (l : List α)
    (h : ¬ (l.map v).Nodup) : ∃ p ∈ pairs l, v p.1 = v p.2 := by
  apply Classical.byContradiction
  intro hn
  apply h
  rw [List.Nodup, List.pairwise_map, pairwise_iff_pairs]
  intro p hp he
  exact hn ⟨p, hp, he⟩

/-! ## The internalised TBox -/

def axTBox : Axiom → List ClassExpr
  | .subClassOf c d => [.or [.not c, d]]
  | .equivalentClasses cs => cs.flatMap fun c => cs.map fun d => .or [.not c, d]
  | .disjointClasses cs => (pairs cs).map fun p => .or [.not p.1, .not p.2]
  | .domain r c => [.or [.not (.some r .thing), c]]
  | .range r c => [.all r c]
  | .disjointUnion a cs =>
      [.or [.not (.cls a), .or cs], .or [.not (.or cs), .cls a]] ++
        (pairs cs).map fun p => .or [.not p.1, .not p.2]
  | .functional r => [.max 1 r .thing]
  | .inverseFunctional r => [.max 1 r.invP .thing]
  | .reflexive r => [.hasSelf r]
  | .irreflexive r => [.not (.hasSelf r)]
  | _ => []

def tboxCE (O : Ontology) : List ClassExpr := O.axioms.flatMap axTBox

section Sound
variable {D : DatatypeMap} {Δ : Type} (I : Interp D Δ)

theorem ext_or2 (c d : ClassExpr) (x : Δ) : I.ext (.or [.not c, d]) x ↔ (I.ext c x → I.ext d x) := by
  simp only [Interp.ext, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, h⟩ hc
    rcases he with rfl | rfl
    · simp only [Interp.ext] at h; exact absurd hc h
    · exact h
  · intro h
    by_cases hc : I.ext c x
    · exact ⟨d, .inr rfl, h hc⟩
    · exact ⟨.not c, .inl rfl, by simp only [Interp.ext]; exact hc⟩

theorem ext_or_nn (c d : ClassExpr) (x : Δ) :
    I.ext (.or [.not c, .not d]) x ↔ ¬ (I.ext c x ∧ I.ext d x) := by
  rw [ext_or2]; simp only [Interp.ext]; tauto

theorem axTBox_sound {N : List IRI} {ax : Axiom} (h : I.sat N ax) {c : ClassExpr}
    (hc : c ∈ axTBox ax) (x : Δ) : I.ext c x := by
  cases ax with
  | subClassOf c' d =>
      simp only [axTBox, List.mem_singleton] at hc; subst hc
      rw [ext_or2]; exact h x
  | equivalentClasses cs =>
      simp only [axTBox, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨c', hc', d, hd, rfl⟩ := hc
      rw [ext_or2]; exact h c' hc' d hd x
  | disjointClasses cs =>
      simp only [axTBox, List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      rw [ext_or_nn]; exact (pairwise_iff_pairs.1 h) p hp x
  | domain r c' =>
      simp only [axTBox, List.mem_singleton] at hc; subst hc
      rw [ext_or2]; intro hs
      simp only [Interp.ext] at hs
      obtain ⟨y, hy, _⟩ := hs
      exact h x y hy
  | range r c' =>
      simp only [axTBox, List.mem_singleton] at hc; subst hc
      simp only [Interp.ext]; intro y hy; exact h x y hy
  | disjointUnion a cs =>
      simp only [axTBox, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hc
      rcases hc with (rfl | rfl) | ⟨p, hp, rfl⟩
      · rw [ext_or2]; intro ha
        simp only [Interp.ext] at ha ⊢
        obtain ⟨e, he, hx⟩ := (h.1 x).1 ha
        exact ⟨e, he, hx⟩
      · rw [ext_or2]; intro ho
        simp only [Interp.ext] at ho ⊢
        obtain ⟨e, he, hx⟩ := ho
        exact (h.1 x).2 ⟨e, he, hx⟩
      · rw [ext_or_nn]; exact (pairwise_iff_pairs.1 h.2) p hp x
  | functional r =>
      simp only [axTBox, List.mem_singleton] at hc; subst hc
      simp only [Interp.ext, AtMost]
      intro l hl hall
      match l, hl, hall with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: b :: t, hl, hall =>
          exfalso
          have hab : a ≠ b := by
            have := (List.nodup_cons.1 hl).1; intro e; subst e; simp at this
          exact hab (h x a b (hall a (by simp)).1 (hall b (by simp)).1)
  | inverseFunctional r =>
      simp only [axTBox, List.mem_singleton] at hc; subst hc
      simp only [Interp.ext, AtMost]
      intro l hl hall
      match l, hl, hall with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: b :: t, hl, hall =>
          exfalso
          have hab : a ≠ b := by
            have := (List.nodup_cons.1 hl).1; intro e; subst e; simp at this
          have ha := (prop_invP I r a x).1 (hall a (by simp)).1
          have hb := (prop_invP I r b x).1 (hall b (by simp)).1
          exact hab (h x a b ha hb)
  | reflexive r =>
      simp only [axTBox, List.mem_singleton] at hc; subst hc
      simp only [Interp.ext]; exact h x
  | irreflexive r =>
      simp only [axTBox, List.mem_singleton] at hc; subst hc
      simp only [Interp.ext]; exact h x
  | _ => simp [axTBox] at hc

theorem tboxCE_sound {O : Ontology} (hM : Model O I) {c : ClassExpr} (hc : c ∈ tboxCE O)
    (x : Δ) : I.ext c x := by
  simp only [tboxCE, List.mem_flatMap] at hc
  obtain ⟨ax, hax, hc⟩ := hc
  exact axTBox_sound I (hM ax hax) hc x

end Sound

/-! ## Rules -/

/-- Rules with one premise. -/
def decF : Fact → Option (List (List Fact))
  | .mem x (.and cs) true => some [cs.map fun c => .mem x c true]
  | .mem x (.and cs) false => some (cs.map fun c => [.mem x c false])
  | .mem x (.or cs) true => some (cs.map fun c => [.mem x c true])
  | .mem x (.or cs) false => some [cs.map fun c => .mem x c false]
  | .mem x (.not c) p => some [[.mem x c (!p)]]
  | .mem x (.exact n r c) true => some [[.mem x (.min n r c) true, .mem x (.max n r c) true]]
  | .mem x (.exact n r c) false => some [[.mem x (.min n r c) false], [.mem x (.max n r c) false]]
  | .mem x (.hasSelf r) true => some [[.edge r x x]]
  | .mem x (.hasValue r a) p => some [[.mem x (.some r (.oneOf [a])) p]]
  | .mem x (.oneOf as) true => some (as.map fun a => [.ind a x])
  | .mem _ .thing false => some []
  | .mem _ .nothing true => some []
  | .mem _ (.min 0 _ _) false => some []
  | .neq x y => if x = y then some [] else none
  | .edge .bot _ _ => some []
  | .edge r x y => some [[.edge r.invP y x]]
  | .eq x y => some [[.eq y x]]
  | _ => none

/-- Rules with two premises. -/
def pairF : Fact → Fact → Option (List (List Fact))
  | .mem x c true, .mem x' c' false => if x = x' ∧ ceq c c' = true then some [] else none
  | .mem x (.all r c) true, .edge r' x' y =>
      if r = r' ∧ x = x' then some [[.mem y c true]] else none
  | .mem x (.some r c) false, .edge r' x' y =>
      if r = r' ∧ x = x' then some [[.mem y c false]] else none
  | .mem x (.hasSelf r) false, .edge r' x' y =>
      if r = r' ∧ x = x' ∧ y = x then some [] else none
  | .mem x (.oneOf as) false, .ind a z => if a ∈ as then some [[.neq x z]] else none
  | .ind a x, .ind a' y => if a = a' then some [[.eq x y]] else none
  | .eq x y, f => some [[f.rename fun z => if z = x then y else z]]
  | _, _ => none

/-- The end of a path of edges along a role chain starting at `x`. -/
def chainF : List ObjProp → List Fact → Nat → Option Nat
  | [], [], x => some x
  | r :: ch, .edge r' x' y :: ps, x => if r = r' ∧ x = x' then chainF ch ps y else none
  | _, _, _ => none

/-- ABox and RBox axioms applied to premises. -/
def axF : Axiom → List Fact → Option (List (List Fact))
  | .classAssertion c a, [.ind a' x] => if a = a' then some [[.mem x c true]] else none
  | .objectPropertyAssertion r a b, [.ind a' x, .ind b' y] =>
      if a = a' ∧ b = b' then some [[.edge r x y]] else none
  | .negativeObjectPropertyAssertion r a b, [.ind a' x, .ind b' y, .edge r' x' y'] =>
      if a = a' ∧ b = b' ∧ r = r' ∧ x = x' ∧ y = y' then some [] else none
  | .sameIndividual as, [.ind a x, .ind b y] =>
      if a ∈ as ∧ b ∈ as then some [[.eq x y]] else none
  | .differentIndividuals as, [.ind a x, .ind b y] =>
      if (a, b) ∈ pairs as then some [[.neq x y]] else none
  | .subObjectPropertyOf ch s, ps@(.edge _ x _ :: _) =>
      match chainF ch ps x with
      | some z => some [[.edge s x z]]
      | none => none
  | .equivalentObjectProperties rs, [.edge r x y] =>
      if r ∈ rs then some [rs.map fun s => .edge s x y] else none
  | .inverseObjectProperties r s, [.edge r' x y] =>
      if r' = r then some [[.edge s y x]] else if r' = s then some [[.edge r y x]] else none
  | .transitive t, [.edge t1 x y, .edge t2 y' z] =>
      if t1 = t ∧ t2 = t ∧ y = y' then some [[.edge t x z]] else none
  | .symmetric t, [.edge t' x y] => if t' = t then some [[.edge t y x]] else none
  | .disjointObjectProperties rs, [.edge r x y, .edge s x' y'] =>
      if (r, s) ∈ pairs rs ∧ x = x' ∧ y = y' then some [] else none
  | .asymmetric t, [.edge t1 x y, .edge t2 y' x'] =>
      if t1 = t ∧ t2 = t ∧ x = x' ∧ y = y' then some [] else none
  | _, _ => none

def fresh (fs : List Fact) (y : Nat) : Bool := fs.all fun f => f.vars.all (· < y)

/-- `n` fresh pairwise distinct `r`-successors of `x` in `c` (polarity `p`)
numbered from `y`. -/
def genFacts (x : Nat) (r : ObjProp) (c : ClassExpr) (p : Bool) (y n : Nat) : List Fact :=
  (List.range n).flatMap (fun k => [.edge r x (y + k), .mem (y + k) c p]) ++
    (pairs (List.range n)).map fun q => .neq (y + q.1) (y + q.2)

def genF (f : Fact) (y : Nat) : Option (List (List Fact)) :=
  match f with
  | .mem x (.some r c) true => some [genFacts x r c true y 1]
  | .mem x (.all r c) false => some [genFacts x r c false y 1]
  | .mem x (.min n r c) true => some [genFacts x r c true y n]
  | .mem x (.max n r c) false => some [genFacts x r c true y (n + 1)]
  | _ => none

def hasEdge (fs : List Fact) (r : ObjProp) (x y : Nat) : Bool :=
  fs.any fun | .edge r' x' y' => r' == r && x' == x && y' == y | _ => false

def hasMem (fs : List Fact) (x : Nat) (c : ClassExpr) : Bool :=
  fs.any fun | .mem x' c' true => x' == x && ceq c' c | _ => false

def mergeOK (fs : List Fact) (x : Nat) (r : ObjProp) (c : ClassExpr) (ys : List Nat) : Bool :=
  ys.all fun y => hasEdge fs r x y && hasMem fs y c

def mergeF (fs : List Fact) (f : Fact) (ys : List Nat) : Option (List (List Fact)) :=
  match f with
  | .mem x (.max n r c) true =>
      if ys.length = n + 1 ∧ mergeOK fs x r c ys = true then
        some ((pairs ys).map fun p => [.eq p.1 p.2]) else none
  | .mem x (.min n r c) false =>
      if ys.length = n ∧ mergeOK fs x r c ys = true then
        some ((pairs ys).map fun p => [.eq p.1 p.2]) else none
  | _ => none

inductive Step where
  /-- one-premise rule at fact `i` -/
  | dec (i : Nat)
  /-- two-premise rule at facts `i`, `j` -/
  | pair (i j : Nat)
  /-- internalised TBox concept `k` at `x` -/
  | gci (k x : Nat)
  /-- source axiom `k` (ABox or RBox) at the facts `is` -/
  | ax (k : Nat) (is : List Nat)
  /-- generating rule at fact `i`, fresh variables from `y` -/
  | gen (i y : Nat)
  /-- `≤`-merge at fact `i` over the successors `ys` -/
  | merge (i : Nat) (ys : List Nat)
  /-- case split `x ∈ c` or `x ∉ c` -/
  | cut (x : Nat) (c : ClassExpr)
  /-- fresh variable `x` for the individual `a` -/
  | name (a : Individual) (x : Nat)
deriving Repr, Inhabited

/-- The source with its internalised TBox and axioms as arrays (looked up by
position in every step; the proofs say they are the lists of the source). -/
structure Ctx where
  O : Ontology
  tb : Array ClassExpr
  ax : Array Axiom
  htb : tb.toList = tboxCE O
  hax : ax.toList = O.axioms

def Ctx.of (O : Ontology) : Ctx := ⟨O, (tboxCE O).toArray, O.axioms.toArray, by simp, by simp⟩

def apply (C : Ctx) (fs : List Fact) : Step → Option (List (List Fact))
  | .dec i => fs[i]?.bind decF
  | .pair i j => match fs[i]?, fs[j]? with
      | some f, some g => pairF f g
      | _, _ => none
  | .gci k x => C.tb[k]?.map fun c => [[.mem x c true]]
  | .ax k is => match C.ax[k]?, is.mapM (fs[·]?) with
      | some a, some ps => axF a ps
      | _, _ => none
  | .gen i y => if fresh fs y then fs[i]?.bind (genF · y) else none
  | .merge i ys => fs[i]?.bind (mergeF fs · ys)
  | .cut x c => some [[.mem x c true], [.mem x c false]]
  | .name a x => if fresh fs x then some [[.ind a x]] else none

inductive Proof where
  | node (s : Step) (kids : List Proof)
deriving Repr, Inhabited

mutual
def check (C : Ctx) (fs : List Fact) : Proof → Bool
  | .node s kids =>
    match apply C fs s with
    | none => false
    | some news => checkKids C fs news kids
def checkKids (C : Ctx) (fs : List Fact) : List (List Fact) → List Proof → Bool
  | [], [] => true
  | n :: ns, k :: ks => check C (fs ++ n) k && checkKids C fs ns ks
  | _, _ => false
end

/-! ## Soundness of the rules -/

section RuleSound
variable {D : DatatypeMap} {Δ : Type} (I : Interp D Δ)

/-- A step is sound at `fs`: every valuation satisfying `fs` extends to one
satisfying `fs` and some child. -/
def StepOK (fs : List Fact) (news : List (List Fact)) : Prop :=
  ∀ v, Sat I v fs → ∃ n ∈ news, ∃ w, Sat I w fs ∧ Sat I w n

theorem ok_same {fs : List Fact} {news : List (List Fact)}
    (h : ∀ v, Sat I v fs → ∃ n ∈ news, Sat I v n) : StepOK I fs news := by
  intro v hv
  obtain ⟨n, hn, h⟩ := h v hv
  exact ⟨n, hn, v, hv, h⟩

theorem sat_map_iff {v : Nat → Δ} {α : Type} (l : List α) (g : α → Fact) :
    Sat I v (l.map g) ↔ ∀ a ∈ l, (g a).holds I v := by
  simp [Sat]

theorem sat_single {v : Nat → Δ} (f : Fact) : Sat I v [f] ↔ f.holds I v := by
  simp [Sat]

theorem decF_sound {f : Fact} {news : List (List Fact)} (hd : decF f = some news)
    {v : Nat → Δ} (h : f.holds I v) : ∃ n ∈ news, Sat I v n := by
  unfold decF at hd
  split at hd <;> (try simp only [Option.some.injEq] at hd) <;> (try subst hd)
  all_goals (try simp only [Fact.holds, Interp.ext] at h)
  · -- and true
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [sat_map_iff]; intro c hc; exact h c hc
  · -- and false
    simp only [not_forall] at h
    obtain ⟨c, hc, hn⟩ := h
    exact ⟨_, List.mem_map_of_mem hc, (sat_single I _).2 hn⟩
  · obtain ⟨c, hc, hx⟩ := h
    exact ⟨_, List.mem_map_of_mem hc, (sat_single I _).2 hx⟩
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [sat_map_iff]; intro c hc hx; exact h ⟨c, hc, hx⟩
  · rename_i x c p
    refine ⟨_, List.mem_singleton_self _, (sat_single I _).2 ?_⟩
    cases p <;> simp only [Fact.holds, Interp.ext, Bool.not_false, Bool.not_true] at h ⊢
    · exact Classical.not_not.1 h
    · exact h
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [Sat, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Fact.holds, Interp.ext]
    exact ⟨h.1, h.2⟩
  · rw [not_and_or] at h
    rcases h with h | h
    · exact ⟨_, .head _, (sat_single I _).2 (by simp only [Fact.holds, Interp.ext]; exact h)⟩
    · exact ⟨_, .tail _ (.head _), (sat_single I _).2 (by simp only [Fact.holds, Interp.ext]; exact h)⟩
  · exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 h⟩
  · rename_i x r a p
    refine ⟨_, List.mem_singleton_self _, (sat_single I _).2 ?_⟩
    have e : I.ext (.some r (.oneOf [a])) (v x) ↔ I.prop r (v x) (I.ind a) := by
      simp only [Interp.ext, List.mem_singleton, exists_eq_left]
      exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hy => ⟨_, hy, rfl⟩⟩
    cases p
    · simp only [Fact.holds] at h ⊢; rw [e]; simpa only [Interp.ext] using h
    · simp only [Fact.holds] at h ⊢; rw [e]; simpa only [Interp.ext] using h
  · obtain ⟨a, ha, hx⟩ := h
    exact ⟨_, List.mem_map_of_mem ha, (sat_single I _).2 hx⟩
  all_goals first
    | (exact absurd trivial h)
    | (exact h.elim)
    | (exact absurd (show AtLeast 0 _ from ⟨[], List.nodup_nil, rfl, by simp⟩) h)
    | (simp at hd; done)
    | (simp only [Interp.prop] at h; done)
    | (exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 ((prop_invP I _ _ _).2 h)⟩)
    | (exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (Eq.symm h)⟩)
    | (split at hd
       · simp only [Option.some.injEq] at hd; subst hd
         rename_i hxy; subst hxy; exact absurd rfl h
       · simp at hd)

theorem subst_sound {v : Nat → Δ} {x y : Nat} (hf : v x = v y) {g : Fact} (hg : g.holds I v) :
    (g.rename fun z => if z = x then y else z).holds I v := by
  rw [holds_rename]
  have : (v ∘ fun z => if z = x then y else z) = v := by
    funext z; simp only [Function.comp]; split
    · subst z; exact hf.symm
    · rfl
  rw [this]; exact hg

theorem pairF_sound {f g : Fact} {news : List (List Fact)} (hd : pairF f g = some news)
    {v : Nat → Δ} (hf : f.holds I v) (hg : g.holds I v) : ∃ n ∈ news, Sat I v n := by
  unfold pairF at hd
  split at hd
  · rename_i x c x' c'
    simp only [Option.ite_none_right_eq_some] at hd
    obtain ⟨⟨rfl, he⟩, _⟩ := hd
    rw [ceq_sound he] at hf
    exact absurd hf hg
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd
    simp only [Fact.holds, Interp.ext] at hf hg
    exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (hf _ hg)⟩
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd
    simp only [Fact.holds, Interp.ext, not_exists, not_and] at hf hg
    exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (hf _ hg)⟩
  · simp only [Option.ite_none_right_eq_some] at hd
    obtain ⟨⟨rfl, rfl, rfl⟩, _⟩ := hd
    simp only [Fact.holds, Interp.ext] at hf hg
    exact absurd hg hf
  · rename_i x as a z
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨ha, rfl⟩ := hd
    simp only [Fact.holds, Interp.ext, not_exists, not_and] at hf hg
    refine ⟨_, List.mem_singleton_self _, (sat_single I _).2 ?_⟩
    simp only [Fact.holds]
    intro e; exact hf a ha (e.trans hg)
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [Fact.holds] at hf hg
    exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (hf.trans hg.symm)⟩
  · simp only [Option.some.injEq] at hd; subst hd
    exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (subst_sound I hf hg)⟩
  · exact absurd hd (by simp)

theorem chainF_sound {v : Nat → Δ} :
    ∀ {ch : List ObjProp} {ps : List Fact} {x z : Nat}, chainF ch ps x = some z →
      Sat I v ps → I.chain ch (v x) (v z)
  | [], [], x, z, h, _ => by
      simp only [chainF, Option.some.injEq] at h; subst h; simp [Interp.chain]
  | r :: ch, .edge r' x' y :: ps, x, z, h, hs => by
      simp only [chainF] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        have h1 : I.prop r (v x) (v y) := hs _ (.head _)
        exact ⟨_, h1, chainF_sound h (fun f hf => hs f (.tail _ hf))⟩
      · exact absurd h (by simp)
  | [], _ :: _, _, _, h, _ => by simp [chainF] at h
  | _ :: _, [], _, _, h, _ => by simp [chainF] at h
  | _ :: _, .mem .. :: _, _, _, h, _ => by simp [chainF] at h
  | _ :: _, .eq .. :: _, _, _, h, _ => by simp [chainF] at h
  | _ :: _, .neq .. :: _, _, _, h, _ => by simp [chainF] at h
  | _ :: _, .ind .. :: _, _, _, h, _ => by simp [chainF] at h

theorem axF_sound {N : List IRI} {a : Axiom} (ha : I.sat N a) {ps : List Fact}
    {news : List (List Fact)} (hd : axF a ps = some news) {v : Nat → Δ} (hp : Sat I v ps) :
    ∃ n ∈ news, Sat I v n := by
  have hp' : ∀ f ∈ ps, f.holds I v := hp
  unfold axF at hd
  split at hd
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Fact.holds] at hp'
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    refine ⟨_, List.mem_singleton_self _, (sat_single I _).2 ?_⟩
    simp only [Fact.holds]; rw [hp']; exact ha
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd
    refine ⟨_, List.mem_singleton_self _, (sat_single I _).2 ?_⟩
    simp only [Fact.holds]; rw [hp'.1, hp'.2]; exact ha
  · simp only [Option.ite_none_right_eq_some] at hd
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, _⟩ := hd
    obtain ⟨h1, h2, h3⟩ := hp'
    rw [h1, h2] at h3; exact absurd h3 ha
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hd
    refine ⟨_, List.mem_singleton_self _, (sat_single I _).2 ?_⟩
    simp only [Fact.holds]; rw [hp'.1, hp'.2]; exact ha _ h1 _ h2
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨h1, rfl⟩ := hd
    refine ⟨_, List.mem_singleton_self _, (sat_single I _).2 ?_⟩
    simp only [Fact.holds]; rw [hp'.1, hp'.2]; exact (pairwise_iff_pairs.1 ha) _ h1
  · rename_i ch s _ x _ _ _
    split at hd
    · rename_i z hz
      simp only [Option.some.injEq] at hd; subst hd
      exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (ha _ _ (chainF_sound I hz hp))⟩
    · exact absurd hd (by simp)
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨h1, rfl⟩ := hd
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [sat_map_iff]; intro s hs; exact ha _ h1 _ hs _ _ hp'
  · split at hd
    · rename_i h1; subst h1
      simp only [Option.some.injEq] at hd; subst hd
      exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 ((ha _ _).1 hp')⟩
    · split at hd
      · rename_i h2; subst h2
        simp only [Option.some.injEq] at hd; subst hd
        exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 ((ha _ _).2 hp')⟩
      · exact absurd hd (by simp)
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hd
    exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (ha _ _ _ hp'.1 hp'.2)⟩
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨_, List.mem_singleton_self _, (sat_single I _).2 (ha _ _ hp')⟩
  · simp only [Option.ite_none_right_eq_some] at hd
    obtain ⟨⟨h1, rfl, rfl⟩, _⟩ := hd
    exact absurd ⟨hp'.1, hp'.2⟩ ((pairwise_iff_pairs.1 ha) _ h1 _ _)
  · simp only [Option.ite_none_right_eq_some] at hd
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩ := hd
    exact absurd hp'.2 (ha _ _ hp'.1)
  · exact absurd hd (by simp)

/-- The valuation `v` extended by the list `l` at `y, y+1, …`. -/
def extendV (v : Nat → Δ) (y : Nat) (l : List Δ) (z : Nat) : Δ :=
  if h : y ≤ z ∧ z - y < l.length then l[z - y] else v z

theorem extendV_old {v : Nat → Δ} {y : Nat} {l : List Δ} {z : Nat} (h : z < y) :
    extendV v y l z = v z := by
  simp only [extendV]; rw [dif_neg]; omega

theorem extendV_new {v : Nat → Δ} {y : Nat} {l : List Δ} {k : Nat} (h : k < l.length) :
    extendV v y l (y + k) = l[k] := by
  simp only [extendV]
  rw [dif_pos (by omega)]
  congr 1; omega

theorem sat_fresh {fs : List Fact} {y : Nat} (hf : fresh fs y = true) {v : Nat → Δ}
    (l : List Δ) (hv : Sat I v fs) : Sat I (extendV v y l) fs := by
  intro f hfs
  have hvars : ∀ z ∈ f.vars, z < y := by
    have := List.all_eq_true.1 hf f hfs
    simpa using this
  exact (holds_congr I f fun z hz => (extendV_old (hvars z hz)).symm).1 (hv f hfs)

theorem pairs_range_lt {n : Nat} {q : Nat × Nat} (hq : q ∈ pairs (List.range n)) :
    q.1 < q.2 ∧ q.2 < n := by
  have h := (pairwise_iff_pairs (R := fun a b => a < b ∧ b < n)).1 (by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    simp only [List.length_range] at hj
    exact ⟨hij, hj⟩) q hq
  exact h

theorem genFacts_sound {fs : List Fact} {x y : Nat} (hf : fresh fs y = true)
    (hx : x < y) {r : ObjProp} {c : ClassExpr} {p : Bool} {v : Nat → Δ} (hv : Sat I v fs)
    (l : List Δ) (hl : l.Nodup)
    (hall : ∀ d ∈ l, I.prop r (v x) d ∧ (Fact.mem 0 c p).holds I (fun _ => d)) :
    ∃ w, Sat I w fs ∧ Sat I w (genFacts x r c p y l.length) := by
  refine ⟨extendV v y l, sat_fresh I hf l hv, ?_⟩
  intro f hfm
  simp only [genFacts, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hfm
  rcases hfm with ⟨k, hk, rfl | rfl⟩ | ⟨q, hq, rfl⟩
  · simp only [Fact.holds]
    rw [extendV_old hx, extendV_new hk]
    exact (hall _ (List.getElem_mem hk)).1
  · have h2 := (hall _ (List.getElem_mem hk)).2
    cases p <;> simp only [Fact.holds] at h2 ⊢ <;> rw [extendV_new hk] <;> exact h2
  · obtain ⟨h1, h2⟩ := pairs_range_lt hq
    simp only [Fact.holds]
    rw [extendV_new (by omega), extendV_new h2]
    exact (List.pairwise_iff_getElem.1 hl) _ _ (by omega) h2 h1

theorem genF_sound {fs : List Fact} {i y : Nat} {f : Fact} (hfi : fs[i]? = some f)
    (hfr : fresh fs y = true) {news : List (List Fact)} (hd : genF f y = some news)
    {v : Nat → Δ} (hv : Sat I v fs) : ∃ n ∈ news, ∃ w, Sat I w fs ∧ Sat I w n := by
  have hmem := List.mem_of_getElem? hfi
  have hh := hv f hmem
  have hxy : ∀ x, x ∈ f.vars → x < y := by
    have := List.all_eq_true.1 hfr f hmem; simpa using this
  unfold genF at hd
  split at hd <;> (try simp only [Option.some.injEq] at hd) <;> (try subst hd)
  · rename_i x r c
    simp only [Fact.holds, Interp.ext] at hh
    obtain ⟨d, hd1, hd2⟩ := hh
    obtain ⟨w, hw1, hw2⟩ := genFacts_sound I (r := r) (c := c) hfr (hxy x (by simp [Fact.vars])) hv [d]
      (List.nodup_singleton d) (p := true) (by simpa [Fact.holds] using And.intro hd1 hd2)
    exact ⟨_, List.mem_singleton_self _, w, hw1, hw2⟩
  · rename_i x r c
    simp only [Fact.holds, Interp.ext, not_forall] at hh
    obtain ⟨d, hd1, hd2⟩ := hh
    obtain ⟨w, hw1, hw2⟩ := genFacts_sound I (r := r) (c := c) hfr (hxy x (by simp [Fact.vars])) hv [d]
      (List.nodup_singleton d) (p := false) (by simpa [Fact.holds] using And.intro hd1 hd2)
    exact ⟨_, List.mem_singleton_self _, w, hw1, hw2⟩
  · rename_i x n r c
    simp only [Fact.holds, Interp.ext, AtLeast] at hh
    obtain ⟨l, hl, hlen, hall⟩ := hh
    obtain ⟨w, hw1, hw2⟩ := genFacts_sound I (r := r) (c := c) hfr (hxy x (by simp [Fact.vars])) hv l hl
      (p := true) (by simpa [Fact.holds] using hall)
    rw [hlen] at hw2
    exact ⟨_, List.mem_singleton_self _, w, hw1, hw2⟩
  · rename_i x n r c
    simp only [Fact.holds, Interp.ext, AtMost, not_forall, Nat.not_le] at hh
    obtain ⟨l, hl, hall, hlen⟩ := hh
    have hl' : (l.take (n + 1)).Nodup := hl.sublist (List.take_sublist _ _)
    have hlen' : (l.take (n + 1)).length = n + 1 := by simp; omega
    obtain ⟨w, hw1, hw2⟩ := genFacts_sound I (r := r) (c := c) hfr (hxy x (by simp [Fact.vars])) hv
      (l.take (n + 1)) hl' (p := true)
      (by simpa [Fact.holds] using fun d hd => hall d (List.mem_of_mem_take hd))
    rw [hlen'] at hw2
    exact ⟨_, List.mem_singleton_self _, w, hw1, hw2⟩
  · simp at hd

theorem hasEdge_sound {fs : List Fact} {r : ObjProp} {x y : Nat} (h : hasEdge fs r x y = true)
    {v : Nat → Δ} (hv : Sat I v fs) : I.prop r (v x) (v y) := by
  simp only [hasEdge, List.any_eq_true] at h
  obtain ⟨f, hf, he⟩ := h
  cases f with
  | edge r' x' y' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact hv _ hf
  | _ => simp at he

theorem hasMem_sound {fs : List Fact} {x : Nat} {c : ClassExpr} (h : hasMem fs x c = true)
    {v : Nat → Δ} (hv : Sat I v fs) : I.ext c (v x) := by
  simp only [hasMem, List.any_eq_true] at h
  obtain ⟨f, hf, he⟩ := h
  cases f with
  | mem x' c' p =>
      cases p
      · simp at he
      · simp only [Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨rfl, he⟩ := he
        rw [← ceq_sound he]; exact hv _ hf
  | _ => simp at he

theorem merge_pairs {fs : List Fact} {x : Nat} {r : ObjProp} {c : ClassExpr} {ys : List Nat}
    (hok : mergeOK fs x r c ys = true) {v : Nat → Δ} (hv : Sat I v fs)
    (hnd : (ys.map v).Nodup → False) :
    ∃ n ∈ (pairs ys).map (fun p => [Fact.eq p.1 p.2]), Sat I v n := by
  obtain ⟨p, hp, he⟩ := exists_pair_of_not_nodup v ys hnd
  exact ⟨_, List.mem_map_of_mem hp, (sat_single I _).2 he⟩

theorem mergeOK_all {fs : List Fact} {x : Nat} {r : ObjProp} {c : ClassExpr} {ys : List Nat}
    (hok : mergeOK fs x r c ys = true) {v : Nat → Δ} (hv : Sat I v fs) :
    ∀ d ∈ ys.map v, I.prop r (v x) d ∧ I.ext c d := by
  intro d hd
  simp only [List.mem_map] at hd
  obtain ⟨y, hy, rfl⟩ := hd
  have := List.all_eq_true.1 hok y hy
  simp only [Bool.and_eq_true] at this
  exact ⟨hasEdge_sound I this.1 hv, hasMem_sound I this.2 hv⟩

theorem mergeF_sound {fs : List Fact} {f : Fact} (hmem : f ∈ fs) {ys : List Nat}
    {news : List (List Fact)} (hd : mergeF fs f ys = some news) {v : Nat → Δ}
    (hv : Sat I v fs) : ∃ n ∈ news, Sat I v n := by
  have hh := hv f hmem
  unfold mergeF at hd
  split at hd
  · rename_i x n r c
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨⟨hlen, hok⟩, rfl⟩ := hd
    refine merge_pairs I hok hv fun hnd => ?_
    simp only [Fact.holds, Interp.ext, AtMost] at hh
    have := hh _ hnd (mergeOK_all I hok hv)
    simp at this; omega
  · rename_i x n r c
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
    obtain ⟨⟨hlen, hok⟩, rfl⟩ := hd
    refine merge_pairs I hok hv fun hnd => ?_
    simp only [Fact.holds, Interp.ext, AtLeast] at hh
    exact hh ⟨_, hnd, by simp [hlen], mergeOK_all I hok hv⟩
  · exact absurd hd (by simp)

theorem mapM_getElem_sat {fs : List Fact} {is : List Nat} {ps : List Fact}
    (h : is.mapM (fs[·]?) = some ps) {v : Nat → Δ} (hv : Sat I v fs) : Sat I v ps := by
  induction is generalizing ps with
  | nil => simp at h; subst h; intro f hf; simp at hf
  | cons i is ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨f, hf, ps', hps', rfl⟩ := h
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hv _ (List.mem_of_getElem? hf)
      · exact ih hps' g hg

theorem apply_sound {C : Ctx} (hM : Model C.O I) {fs : List Fact} {s : Step}
    {news : List (List Fact)} (h : apply C fs s = some news) : StepOK I fs news := by
  intro v hv
  cases s with
  | dec i =>
      simp only [apply, Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, hd⟩ := h
      obtain ⟨n, hn, hs⟩ := decF_sound I hd (hv f (List.mem_of_getElem? hf))
      exact ⟨n, hn, v, hv, hs⟩
  | pair i j =>
      simp only [apply] at h
      split at h
      · rename_i f g hf hg
        obtain ⟨n, hn, hs⟩ := pairF_sound I h (hv f (List.mem_of_getElem? hf))
          (hv g (List.mem_of_getElem? hg))
        exact ⟨n, hn, v, hv, hs⟩
      · exact absurd h (by simp)
  | gci k x =>
      simp only [apply, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact ⟨_, List.mem_singleton_self _, v, hv,
        (sat_single I _).2 (tboxCE_sound I hM (by
          rw [← C.htb]; exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hc)) _)⟩
  | ax k is =>
      simp only [apply] at h
      split at h
      · rename_i a ps ha hps
        obtain ⟨n, hn, hs⟩ := axF_sound I (hM a (by
          rw [← C.hax]; exact Array.mem_toList_iff.2 (Array.mem_of_getElem? ha))) h
          (mapM_getElem_sat I hps hv)
        exact ⟨n, hn, v, hv, hs⟩
      · exact absurd h (by simp)
  | gen i y =>
      simp only [apply] at h
      split at h
      · rename_i hfr
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨f, hf, hd⟩ := h
        exact genF_sound I hf hfr hd hv
      · exact absurd h (by simp)
  | merge i ys =>
      simp only [apply, Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, hd⟩ := h
      obtain ⟨n, hn, hs⟩ := mergeF_sound I (List.mem_of_getElem? hf) hd hv
      exact ⟨n, hn, v, hv, hs⟩
  | cut x c =>
      simp only [apply, Option.some.injEq] at h; subst h
      by_cases hc : I.ext c (v x)
      · exact ⟨_, .head _, v, hv, (sat_single I _).2 hc⟩
      · exact ⟨_, .tail _ (.head _), v, hv, (sat_single I _).2 hc⟩
  | name a x =>
      simp only [apply] at h
      split at h
      · rename_i hfr
        simp only [Option.some.injEq] at h; subst h
        refine ⟨_, List.mem_singleton_self _, extendV v x [I.ind a], sat_fresh I hfr _ hv, ?_⟩
        refine (sat_single I _).2 ?_
        simp only [Fact.holds]
        have := extendV_new (v := v) (y := x) (l := [I.ind a]) (k := 0) (by simp)
        simpa using this
      · exact absurd h (by simp)

mutual
theorem check_sound {C : Ctx} (hM : Model C.O I) :
    ∀ {fs : List Fact} {p : Proof}, check C fs p = true → ∀ v, ¬ Sat I v fs
  | fs, .node s kids, h, v, hv => by
      simp only [check] at h
      split at h
      · exact absurd h (by simp)
      · rename_i news hn
        obtain ⟨n, hmem, w, hw1, hw2⟩ := apply_sound I hM hn v hv
        exact checkKids_sound hM h hmem w ((sat_append I).2 ⟨hw1, hw2⟩)
theorem checkKids_sound {C : Ctx} (hM : Model C.O I) :
    ∀ {fs : List Fact} {news : List (List Fact)} {kids : List Proof},
      checkKids C fs news kids = true → ∀ {n}, n ∈ news → ∀ w, ¬ Sat I w (fs ++ n)
  | _, [], [], _, _, hn, _, _ => by simp at hn
  | fs, n' :: ns, k :: ks, h, n, hn, w, hw => by
      simp only [checkKids, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hn with rfl | hn
      · exact check_sound hM h.1 w hw
      · exact checkKids_sound hM h.2 hn w hw
  | _, [], _ :: _, h, _, _, _, _ => by simp [checkKids] at h
  | _, _ :: _, [], h, _, _, _, _ => by simp [checkKids] at h
end

end RuleSound

/-! ## Claims -/

def subGoal (a b : IRI) : List Fact := [.mem 0 (.cls a) true, .mem 0 (.cls b) false]
def unsatGoal (a : IRI) : List Fact := [.mem 0 (.cls a) true]

theorem check_inconsistent {C : Ctx} {p : Proof} (h : check C [] p = true) :
    Inconsistent C.O := by
  intro D Δ _ I hM
  exact check_sound I hM h (fun _ => Classical.choice inferInstance) (by simp [Sat])

theorem check_unsat {C : Ctx} {a : IRI} {p : Proof} (h : check C (unsatGoal a) p = true) :
    Unsatisfiable C.O a := by
  intro D Δ _ I hM x hx
  exact check_sound I hM h (fun _ => x) (by simp [Sat, unsatGoal, Fact.holds, Interp.ext]; exact hx)

theorem check_sub {C : Ctx} {a b : IRI} {p : Proof} (h : check C (subGoal a b) p = true) :
    EntailsSub C.O a b := by
  intro D Δ _ I hM x hx
  apply Classical.byContradiction
  intro hn
  exact check_sound I hM h (fun _ => x)
    (by simp [Sat, subGoal, Fact.holds, Interp.ext]; exact ⟨hx, hn⟩)

/-- Proofs offered for the positive claims of a publication. -/
structure PosCert where
  incons : Option Proof
  unsat : IRI → Option Proof
  sub : IRI → IRI → Option Proof
  /-- A published pair `(a, b)` may instead be split at `m`: `a ⊑ m` and
  `m ⊑ b` are proved (directly or split again). Lets the producer prove only
  the transitive reduction of the published taxonomy. -/
  via : IRI → IRI → Option IRI := fun _ _ => none
  /-- Pairs whose `sub` proof is checked once up front; the splits then look
  them up in a hash set instead of replaying the proof at every use. -/
  direct : List (IRI × IRI) := []

def okIncons (C : Ctx) (c : PosCert) : Bool :=
  match c.incons with
  | some p => check C [] p
  | none => false

def okUnsat (C : Ctx) (c : PosCert) (a : IRI) : Bool :=
  okIncons C c || match c.unsat a with
    | some p => check C (unsatGoal a) p
    | none => false

def okSub (C : Ctx) (c : PosCert) (a b : IRI) : Bool :=
  okUnsat C c a || match c.sub a b with
    | some p => check C (subGoal a b) p
    | none => false

/-- A pre-checked pair (in `t`, the hash set of `c.direct`), `okSub`, or a
split at `c.via a b` whose halves pass with depth `n`. -/
def okSubN (C : Ctx) (c : PosCert) (t : Std.HashSet (IRI × IRI)) : Nat → IRI → IRI → Bool
  | 0, a, b => t.contains (a, b) || okSub C c a b
  | n + 1, a, b => t.contains (a, b) || okSub C c a b || match c.via a b with
    | some m => okSubN C c t n a m && okSubN C c t n m b
    | none => false

/-- Depth of the splits: enough for a chain through every row. -/
def viaDepth (p : Publication) : Nat := p.rows.length + 1

def rowPosB (C : Ctx) (c : PosCert) (t : Std.HashSet (IRI × IRI)) (p : Publication)
    (row : PublicationRow) : Bool :=
  match row.supers with
  | none => okUnsat C c row.iri
  | some supers => supers.all (okSubN C c t (viaDepth p) row.iri)

/-- The positive half: inconsistency if published, every published
unsatisfiable class, every published superclass. -/
def checkPosC (C : Ctx) (c : PosCert) (p : Publication) : Bool :=
  (p.consistent || okIncons C c) && c.direct.all (fun d => okSub C c d.1 d.2) &&
    p.rows.all (rowPosB C c (Std.HashSet.ofList c.direct) p)

def checkPos (O : Ontology) (c : PosCert) (p : Publication) : Bool := checkPosC (Ctx.of O) c p

def PosExact (O : Ontology) (p : Publication) : Prop :=
  (p.consistent = false → Inconsistent O) ∧
    ∀ row ∈ p.rows, (row.supers = none → Unsatisfiable O row.iri) ∧
      ∀ supers, row.supers = some supers → ∀ b ∈ supers, EntailsSub O row.iri b

theorem okIncons_sound {C : Ctx} {c : PosCert} (h : okIncons C c = true) : Inconsistent C.O := by
  unfold okIncons at h
  split at h
  · exact check_inconsistent h
  · exact absurd h (by simp)

theorem okUnsat_sound {C : Ctx} {c : PosCert} {a : IRI} (h : okUnsat C c a = true) :
    Unsatisfiable C.O a := by
  unfold okUnsat at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · intro D Δ _ I hM; exact absurd hM (okIncons_sound h D Δ I)
  · split at h
    · exact check_unsat h
    · exact absurd h (by simp)

theorem okSub_sound {C : Ctx} {c : PosCert} {a b : IRI} (h : okSub C c a b = true) :
    EntailsSub C.O a b := by
  unfold okSub at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · intro D Δ _ I hM x hx; exact absurd hx (okUnsat_sound h D Δ I hM x)
  · split at h
    · exact check_sub h
    · exact absurd h (by simp)

theorem okTable_sound {C : Ctx} {c : PosCert}
    (hd : c.direct.all (fun d => okSub C c d.1 d.2) = true) {a b : IRI}
    (h : (Std.HashSet.ofList c.direct).contains (a, b) = true) : EntailsSub C.O a b := by
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  exact okSub_sound (List.all_eq_true.1 hd _ h)

theorem okSubN_sound {C : Ctx} {c : PosCert}
    (hd : c.direct.all (fun d => okSub C c d.1 d.2) = true) :
    ∀ {n : Nat} {a b : IRI}, okSubN C c (Std.HashSet.ofList c.direct) n a b = true →
      EntailsSub C.O a b
  | 0, _, _, h => by
    unfold okSubN at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact okTable_sound hd h
    · exact okSub_sound h
  | n + 1, a, b, h => by
    unfold okSubN at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · exact okTable_sound hd h
      · exact okSub_sound h
    · split at h
      · rw [Bool.and_eq_true] at h
        have h1 := okSubN_sound hd (n := n) h.1
        have h2 := okSubN_sound hd (n := n) h.2
        intro D Δ _ I hM x hx
        exact h2 D Δ I hM x (h1 D Δ I hM x hx)
      · exact absurd h (by simp)

theorem checkPosC_sound {C : Ctx} {c : PosCert} {p : Publication}
    (h : checkPosC C c p = true) : PosExact C.O p := by
  unfold checkPosC at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hd⟩, hrows⟩ := h
  rw [List.all_eq_true] at hrows
  refine ⟨fun hf => ?_, fun row hrow => ?_⟩
  · rw [hf, Bool.false_or] at hc; exact okIncons_sound hc
  · have hr := hrows row hrow
    unfold rowPosB at hr
    refine ⟨fun hn => ?_, fun supers hs b hb => ?_⟩
    · rw [hn] at hr; exact okUnsat_sound hr
    · rw [hs] at hr
      exact okSubN_sound hd (List.all_eq_true.1 hr b hb)

theorem checkPos_sound {O : Ontology} {c : PosCert} {p : Publication}
    (h : checkPos O c p = true) : PosExact O p :=
  checkPosC_sound (C := Ctx.of O) h

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.checkPos_sound
