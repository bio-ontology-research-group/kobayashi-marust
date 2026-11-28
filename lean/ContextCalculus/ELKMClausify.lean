import ContextCalculus.ELAlgorithmEndToEnd
import ContextCalculus.ELFlatDirect
import Mathlib.Data.List.Dedup

/-!
# KM's own OWL EL clausification (Rust `frontend/normalise.rs`, EL part)

The Rust frontend turns an OWL EL ontology into the JSON clauses that
`elcomplete.rs::to_nf` reads. Its scheme, observed on the binary and in
`normalise.rs`:

* every complex class expression `E` gets one definer `Q` (shared by all
  occurrences of `E`) with a *full* definition `Q ≡ E`:
  - `Q ≡ C1 ⊓ … ⊓ Cn`: `Q(x) ⇒ Ci(x)` for each `i`, and `C1(x),…,Cn(x) ⇒ Q(x)`;
  - `Q ≡ ∃r.C`: `Q(x) ⇒ r(x,f_Q(x))`, `Q(x) ⇒ C(f_Q(x))` with a Skolem function
    `f_Q` of its own, and `r(x,y), C(y) ⇒ Q(x)`;
  - `Q ≡ owl:Thing`: `[] ⇒ Q(x)`; `Q ≡ owl:Nothing`: `Q(x) ⇒ []`;
* `SubClassOf(C D)` is `X_C(x) ⇒ X_D(x)`; `EquivalentClasses` gives both
  directions; `DisjointClasses(C1 … Cn)` gives `X_{Ci ⊓ Cj} ⊑ X_⊥` per pair;
  `ObjectPropertyDomain(r C)` is `X_{∃r.⊤} ⊑ X_C`;
* `SubObjectPropertyOf(r s)` is `r(x,y) ⇒ s(x,y)`; a chain
  `r1 ∘ … ∘ rn ⊑ s` (n ≥ 2) is split from the right through fresh roles,
  `r_{n-1}(x,y), r_n(y,z) ⇒ c(x,z)`, …, `r1(x,y), c'(y,z) ⇒ s(x,z)`;
  `TransitiveObjectProperty(r)` is `r ∘ r ⊑ r`; `ReflexiveObjectProperty(r)` is
  `[] ⇒ r(x,x)`; `EquivalentObjectProperties` gives inclusions both ways.

`kmClausify` implements this scheme on Lean OWL syntax and
`kmClausify_entails_iff` proves that the clauses entail exactly the OWL 2
direct-semantics subsumptions between requested classes. Composed with the
recognizer and the worklist (`kmClassify_exact`) this gives the end-to-end
theorem from the OWL ontology through KM's own clause translation.

Differences from the Rust frontend that a refinement proof must bridge:
the Rust frontend additionally runs RBox preprocessing (transitivity and
role-inclusion automata encoded as concept propagations `__trans__…`,
`__ria__…`, vacuous-role pruning, absorption and other passes), and numbers
definers in its own order. Those passes are not modelled here.
-/

namespace ContextCalculus.ELKMClausify

open ContextCalculus
open ContextCalculus.OWL
open ContextCalculus.CheckerTerm
open ContextCalculus.KMCommonRoutingSource
open ContextCalculus.ELFlatDirect (pairsOf pairwise_of_pairsOf ext_and' ext_nothing' ext_some'
  ext_thing' ext_cls')

/-! ## Clause shapes and their truth conditions -/

def vx : FTerm := .var 0
def vy : FTerm := .var 1
def vz : FTerm := .var 2

def C (k : Nat) (t : FTerm) : FLit := .P (.concept k t)
def R (k : Nat) (s t : FTerm) : FLit := .P (.role k s t)

section Shapes

variable {Dom : Type} (M : TModel Dom)

theorem valid_conj (as : List Nat) (b : Nat) :
    valid M ⟨as.map (C · vx), [C b vx]⟩ ↔ ∀ v, (∀ a ∈ as, M.conc a v) → M.conc b v := by
  simp only [valid, sat, List.mem_map, List.mem_singleton, exists_eq_left, C, vx,
    TModel.evalL, TModel.evalT, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h v hv; exact h (fun _ => v) hv
  · intro h ρ hv; exact h (ρ 0) hv

theorem valid_sub (a b : Nat) :
    valid M ⟨[C a vx], [C b vx]⟩ ↔ ∀ v, M.conc a v → M.conc b v := by
  have := valid_conj M [a] b
  simpa using this

theorem valid_bot (a : Nat) : valid M ⟨[C a vx], []⟩ ↔ ∀ v, ¬ M.conc a v := by
  simp only [valid, sat, List.mem_singleton, forall_eq, C, vx, TModel.evalL, TModel.evalT,
    List.not_mem_nil, false_and, exists_false, imp_false]
  exact ⟨fun h v => h (fun _ => v), fun h ρ => h (ρ 0)⟩

theorem valid_roleHalf (a r f : Nat) :
    valid M ⟨[C a vx], [R r vx (.app f vx)]⟩ ↔ ∀ v, M.conc a v → M.rol r v (M.fn f v) := by
  simp only [valid, sat, List.mem_singleton, forall_eq, exists_eq_left, C, R, vx,
    TModel.evalL, TModel.evalT]
  exact ⟨fun h v => h (fun _ => v), fun h ρ => h (ρ 0)⟩

theorem valid_fillerHalf (a b f : Nat) :
    valid M ⟨[C a vx], [C b (.app f vx)]⟩ ↔ ∀ v, M.conc a v → M.conc b (M.fn f v) := by
  simp only [valid, sat, List.mem_singleton, forall_eq, exists_eq_left, C, vx,
    TModel.evalL, TModel.evalT]
  exact ⟨fun h v => h (fun _ => v), fun h ρ => h (ρ 0)⟩

def env (u v w : Dom) : Int → Dom := fun i => if i = 0 then u else if i = 1 then v else w

theorem valid_exLeft (r b a : Nat) :
    valid M ⟨[R r vx vy, C b vy], [C a vx]⟩ ↔
      ∀ u v, M.rol r u v → M.conc b v → M.conc a u := by
  simp only [valid, sat, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_left, C, R, vx, vy, TModel.evalL, TModel.evalT]
  constructor
  · intro h u v h1 h2
    exact h (env u v u) ⟨by simpa [env] using h1, by simpa [env] using h2⟩
  · intro h ρ ⟨h1, h2⟩; exact h _ _ h1 h2

theorem valid_roleSub (r s : Nat) :
    valid M ⟨[R r vx vy], [R s vx vy]⟩ ↔ ∀ u v, M.rol r u v → M.rol s u v := by
  simp only [valid, sat, List.mem_singleton, forall_eq, exists_eq_left, R, vx, vy,
    TModel.evalL, TModel.evalT]
  constructor
  · intro h u v h1; simpa [env] using h (env u v u) (by simpa [env] using h1)
  · intro h ρ h1; exact h _ _ h1

theorem valid_chain (r t s : Nat) :
    valid M ⟨[R r vx vy, R t vy vz], [R s vx vz]⟩ ↔
      ∀ u v w, M.rol r u v → M.rol t v w → M.rol s u w := by
  simp only [valid, sat, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_left, R, vx, vy, vz, TModel.evalL, TModel.evalT]
  constructor
  · intro h u v w h1 h2
    simpa [env] using h (env u v w) ⟨by simpa [env] using h1, by simpa [env] using h2⟩
  · intro h ρ ⟨h1, h2⟩; exact h _ _ _ h1 h2

theorem valid_refl (s : Nat) : valid M ⟨[], [R s vx vx]⟩ ↔ ∀ u, M.rol s u u := by
  simp only [valid, sat, List.not_mem_nil, false_imp_iff, implies_true, List.mem_singleton,
    exists_eq_left, R, vx, TModel.evalL, TModel.evalT, forall_const]
  exact ⟨fun h u => h (fun _ => u), fun h ρ => h (ρ 0)⟩

end Shapes

/-! ## Core axioms -/

/-- The two axiom forms the clausification works on. -/
inductive Core where
  | sub (c d : ClassExpr)
  | role (rs : List IRI) (s : IRI)

def namedIRIs : List ObjProp → Option (List IRI)
  | [] => some []
  | .named r :: rs => (namedIRIs rs).map (r :: ·)
  | _ :: _ => none

/-- Rewrite one axiom into core axioms, mirroring the Rust frontend
(`DisjointClasses` through `Ci ⊓ Cj ⊑ ⊥`, domains through `∃r.⊤ ⊑ C`,
transitivity as `r ∘ r ⊑ r`, reflexivity as the empty chain). -/
def desugar : Axiom → Option (List Core)
  | .subClassOf c d => some [.sub c d]
  | .equivalentClasses cs => some (cs.flatMap fun c => cs.map fun d => .sub c d)
  | .disjointClasses cs => some ((pairsOf cs).map fun p => .sub (.and [p.1, p.2]) .nothing)
  | .domain (.named r) c => some [.sub (.some (.named r) .thing) c]
  | .subObjectPropertyOf rs (.named s) => (namedIRIs rs).map fun ns => [.role ns s]
  | .equivalentObjectProperties rs =>
      (namedIRIs rs).map fun ns => ns.flatMap fun r => ns.map fun s => .role [r] s
  | .transitive (.named r) => some [.role [r, r] r]
  | .reflexive (.named r) => some [.role [] r]
  | .declareClass _ | .declareObjectProperty _ | .declareDataProperty _
  | .declareNamedIndividual _ | .declareDatatype _ | .declareAnnotationProperty _ => some []
  | _ => none

def satCore {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) : Core → Prop
  | .sub c d => ∀ x, I.ext c x → I.ext d x
  | .role rs s => ∀ x y, I.chain (rs.map .named) x y → I.prop (.named s) x y

theorem namedIRIs_spec : ∀ {rs : List ObjProp} {ns : List IRI}, namedIRIs rs = some ns →
    rs = ns.map ObjProp.named
  | [], ns, h => by simp [namedIRIs] at h; subst h; rfl
  | .named r :: rs, ns, h => by
      simp only [namedIRIs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      simp [namedIRIs_spec ht]
  | .inv _ :: _, _, h | .top :: _, _, h | .bot :: _, _, h => by simp [namedIRIs] at h

theorem pairsOf_of_pairwise {α : Type} {Rel : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise Rel → ∀ p ∈ pairsOf l, Rel p.1 p.2
  | [], _, _, hp => by cases hp
  | a :: t, h, p, hp => by
      rcases List.pairwise_cons.mp h with ⟨ha, ht⟩
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
        exact ha b hb
      · exact pairsOf_of_pairwise ht p hp

theorem chain_single {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (p : ObjProp)
    (x y : Dom) : I.chain [p] x y ↔ I.prop p x y := by
  simp [Interp.chain]

theorem chain_cons {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (p : ObjProp)
    (ps : List ObjProp) (x z : Dom) :
    I.chain (p :: ps) x z ↔ ∃ y, I.prop p x y ∧ I.chain ps y z := by
  simp [Interp.chain]

/-- Desugaring preserves satisfaction. -/
theorem desugar_sat {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (N : List IRI)
    {ax : Axiom} {cs : List Core} (h : desugar ax = some cs) :
    I.sat N ax ↔ ∀ c ∈ cs, satCore I c := by
  cases ax with
  | subClassOf c d =>
      simp only [desugar, Option.some.injEq] at h; subst h
      simp [Interp.sat, satCore]
  | equivalentClasses cs' =>
      simp only [desugar, Option.some.injEq] at h; subst h
      simp only [Interp.sat]
      constructor
      · intro hs c hc
        simp only [List.mem_flatMap, List.mem_map] at hc
        obtain ⟨c, hc, d, hd, rfl⟩ := hc
        exact hs c hc d hd
      · intro hs c hc d hd
        exact hs (.sub c d) (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩)
  | disjointClasses cs' =>
      simp only [desugar, Option.some.injEq] at h; subst h
      simp only [Interp.sat, List.mem_map]
      constructor
      · rintro hs _ ⟨p, hp, rfl⟩ x hx
        rw [ext_and'] at hx
        rw [ext_nothing']
        exact pairsOf_of_pairwise hs p hp x
          ⟨hx _ List.mem_cons_self, hx _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · intro hs
        apply pairwise_of_pairsOf
        intro p hp x ⟨h1, h2⟩
        have := hs (.sub (.and [p.1, p.2]) .nothing) ⟨p, hp, rfl⟩ x
        rw [ext_and', ext_nothing'] at this
        exact this (by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact h1
          · rw [List.mem_singleton.mp hc]; exact h2)
  | domain r c =>
      cases r <;> simp only [desugar, Option.some.injEq, reduceCtorEq] at h
      subst h
      simp only [Interp.sat, List.mem_singleton, forall_eq, satCore]
      constructor
      · intro hs x hx
        rw [ext_some'] at hx
        obtain ⟨y, hy, _⟩ := hx
        exact hs x y hy
      · intro hs x y hxy
        exact hs x ((ext_some' _ _ _ _).mpr ⟨y, hxy, (ext_thing' _ _).mpr trivial⟩)
  | subObjectPropertyOf rs r =>
      cases r <;> simp only [desugar, Option.map_eq_some_iff, reduceCtorEq] at h
      obtain ⟨ns, hns, rfl⟩ := h
      rw [namedIRIs_spec hns]
      simp [Interp.sat, satCore]
  | equivalentObjectProperties rs =>
      simp only [desugar, Option.map_eq_some_iff] at h
      obtain ⟨ns, hns, rfl⟩ := h
      rw [namedIRIs_spec hns]
      simp only [Interp.sat]
      constructor
      · intro hs c hc
        simp only [List.mem_flatMap, List.mem_map] at hc
        obtain ⟨r, hr, s, hs', rfl⟩ := hc
        intro x y hxy
        exact hs _ (List.mem_map.mpr ⟨r, hr, rfl⟩) _ (List.mem_map.mpr ⟨s, hs', rfl⟩) x y
          ((chain_single I _ x y).mp (by simpa using hxy))
      · intro hs r hr s hs' x y hxy
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        obtain ⟨s', hs'', rfl⟩ := List.mem_map.mp hs'
        exact hs (.role [r'] s') (List.mem_flatMap.mpr ⟨r', hr', List.mem_map.mpr ⟨s', hs'', rfl⟩⟩)
          x y ((chain_single I _ x y).mpr hxy)
  | transitive r =>
      cases r <;> simp only [desugar, Option.some.injEq, reduceCtorEq] at h
      subst h
      simp only [Interp.sat, List.mem_singleton, forall_eq, satCore, List.map]
      constructor
      · intro hs x z hxz
        obtain ⟨y, h1, h2⟩ := (chain_cons I _ _ x z).mp hxz
        exact hs x y z h1 ((chain_single I _ y z).mp h2)
      · intro hs x y z h1 h2
        exact hs x z ((chain_cons I _ _ x z).mpr ⟨y, h1, (chain_single I _ y z).mpr h2⟩)
  | reflexive r =>
      cases r <;> simp only [desugar, Option.some.injEq, reduceCtorEq] at h
      subst h
      simp only [Interp.sat, List.mem_singleton, forall_eq, satCore, List.map]
      constructor
      · intro hs x y hxy
        simp only [Interp.chain] at hxy
        subst hxy
        exact hs x
      · intro hs x
        exact hs x x (by simp [Interp.chain])
  | declareClass _ | declareObjectProperty _ | declareDataProperty _
  | declareNamedIndividual _ | declareDatatype _ | declareAnnotationProperty _ =>
      simp only [desugar, Option.some.injEq] at h; subst h
      simp [Interp.sat]
  | _ => simp [desugar] at h

/-! ## EL class expressions with decidable equality

`OWL.ClassExpr` has no `DecidableEq` (it is nested and carries data ranges),
so definer sharing works on this EL copy. -/

inductive ELExpr where
  | cls (a : IRI)
  | thing
  | nothing
  | and (cs : List ELExpr)
  | some (r : IRI) (c : ELExpr)
deriving Repr, Inhabited

mutual
def ELExpr.beq : ELExpr → ELExpr → Bool
  | .cls a, .cls b => a == b
  | .thing, .thing => true
  | .nothing, .nothing => true
  | .and cs, .and ds => ELExpr.beqList cs ds
  | .some r c, .some s d => r == s && ELExpr.beq c d
  | _, _ => false
def ELExpr.beqList : List ELExpr → List ELExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => ELExpr.beq a b && ELExpr.beqList as bs
  | _, _ => false
end

mutual
theorem ELExpr.beq_iff : ∀ (a b : ELExpr), ELExpr.beq a b = true ↔ a = b
  | .cls a, .cls b => by simp [ELExpr.beq]
  | .thing, .thing => by simp [ELExpr.beq]
  | .nothing, .nothing => by simp [ELExpr.beq]
  | .and cs, .and ds => by simp [ELExpr.beq, ELExpr.beqList_iff cs ds]
  | .some r c, .some s d => by simp [ELExpr.beq, ELExpr.beq_iff c d]
  | .cls _, .thing | .cls _, .nothing | .cls _, .and _ | .cls _, .some _ _
  | .thing, .cls _ | .thing, .nothing | .thing, .and _ | .thing, .some _ _
  | .nothing, .cls _ | .nothing, .thing | .nothing, .and _ | .nothing, .some _ _
  | .and _, .cls _ | .and _, .thing | .and _, .nothing | .and _, .some _ _
  | .some _ _, .cls _ | .some _ _, .thing | .some _ _, .nothing | .some _ _, .and _ => by
      simp [ELExpr.beq]
theorem ELExpr.beqList_iff : ∀ (as bs : List ELExpr), ELExpr.beqList as bs = true ↔ as = bs
  | [], [] => by simp [ELExpr.beqList]
  | a :: as, b :: bs => by simp [ELExpr.beqList, ELExpr.beq_iff a b, ELExpr.beqList_iff as bs]
  | [], _ :: _ | _ :: _, [] => by simp [ELExpr.beqList]
end

instance : DecidableEq ELExpr := fun a b => decidable_of_iff _ (ELExpr.beq_iff a b)

mutual
def toCE : ELExpr → ClassExpr
  | .cls a => .cls a
  | .thing => .thing
  | .nothing => .nothing
  | .and cs => .and (toCEList cs)
  | .some r c => .some (.named r) (toCE c)
def toCEList : List ELExpr → List ClassExpr
  | [] => []
  | c :: cs => toCE c :: toCEList cs
end

theorem toCEList_eq : ∀ cs : List ELExpr, toCEList cs = cs.map toCE
  | [] => rfl
  | c :: cs => by simp [toCEList, toCEList_eq cs]

mutual
/-- Read an OWL EL class expression (`none` outside EL). -/
def ofCE : ClassExpr → Option ELExpr
  | .cls a => some (.cls a)
  | .thing => some .thing
  | .nothing => some .nothing
  | .and cs => (ofCEList cs).map .and
  | .some (.named r) c => (ofCE c).map (.some r)
  | _ => none
def ofCEList : List ClassExpr → Option (List ELExpr)
  | [] => some []
  | c :: cs =>
      match ofCE c, ofCEList cs with
      | some e, some es => some (e :: es)
      | _, _ => none
end

mutual
theorem toCE_ofCE : ∀ {E : ClassExpr} {e : ELExpr}, ofCE E = some e → toCE e = E
  | .cls a, e, h => by simp [ofCE] at h; subst h; rfl
  | .thing, e, h => by simp [ofCE] at h; subst h; rfl
  | .nothing, e, h => by simp [ofCE] at h; subst h; rfl
  | .and cs, e, h => by
      simp only [ofCE, Option.map_eq_some_iff] at h
      obtain ⟨out, hout, rfl⟩ := h
      simp [toCE, toCEList_ofCEList hout]
  | .some (.named r) c, e, h => by
      simp only [ofCE, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp [toCE, toCE_ofCE hc']
  | .some (.inv _) _, _, h | .some .top _, _, h | .some .bot _, _, h => by simp [ofCE] at h
  | .or _, _, h | .not _, _, h | .all _ _, _, h | .oneOf _, _, h | .hasValue _ _, _, h
  | .hasSelf _, _, h | .min _ _ _, _, h | .max _ _ _, _, h | .exact _ _ _, _, h
  | .dataSome _ _, _, h | .dataAll _ _, _, h | .dataHasValue _ _, _, h
  | .dataMin _ _ _, _, h | .dataMax _ _ _, _, h | .dataExact _ _ _, _, h => by
      simp [ofCE] at h
theorem toCEList_ofCEList : ∀ {cs : List ClassExpr} {es : List ELExpr},
    ofCEList cs = some es → toCEList es = cs
  | [], es, h => by simp [ofCEList] at h; subst h; rfl
  | c :: cs, es, h => by
      simp only [ofCEList] at h
      split at h
      · rename_i e es' he hes
        simp only [Option.some.injEq] at h
        subst h
        simp [toCEList, toCE_ofCE he, toCEList_ofCEList hes]
      · cases h
end

theorem ext_toCE_and {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (cs : List ELExpr)
    (x : Dom) : I.ext (toCE (.and cs)) x ↔ ∀ c ∈ cs, I.ext (toCE c) x := by
  simp only [toCE, toCEList_eq, ext_and', List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

theorem ext_toCE_some {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (r : IRI) (c : ELExpr)
    (x : Dom) : I.ext (toCE (.some r c)) x ↔ ∃ y, I.role r x y ∧ I.ext (toCE c) y := by
  simp only [toCE, ext_some', Interp.prop]

/-! ## Core axioms over EL expressions -/

inductive ECore where
  | sub (c d : ELExpr)
  | role (rs : List IRI) (s : IRI)

def eCore : Core → Option ECore
  | .sub c d =>
      match ofCE c, ofCE d with
      | some e, some f => some (.sub e f)
      | _, _ => none
  | .role rs s => some (.role rs s)

def satE {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) : ECore → Prop
  | .sub c d => ∀ x, I.ext (toCE c) x → I.ext (toCE d) x
  | .role rs s => ∀ x y, I.chain (rs.map .named) x y → I.prop (.named s) x y

theorem eCore_sat {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) {k : Core} {e : ECore}
    (h : eCore k = some e) : satCore I k ↔ satE I e := by
  cases k with
  | sub c d =>
      simp only [eCore] at h
      split at h
      · rename_i e' f' hc hd
        simp only [Option.some.injEq] at h
        subst h
        simp [satCore, satE, toCE_ofCE hc, toCE_ofCE hd]
      · cases h
  | role rs s =>
      simp only [eCore, Option.some.injEq] at h
      subst h
      rfl

def eCores : List Core → Option (List ECore)
  | [] => some []
  | k :: ks =>
      match eCore k, eCores ks with
      | some e, some es => some (e :: es)
      | _, _ => none

theorem eCores_sat {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) :
    ∀ {ks : List Core} {es : List ECore}, eCores ks = some es →
      ((∀ k ∈ ks, satCore I k) ↔ ∀ e ∈ es, satE I e)
  | [], es, h => by simp [eCores] at h; subst h; simp
  | k :: ks, es, h => by
      simp only [eCores] at h
      split at h
      · rename_i e es' he hes
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.mem_cons, forall_eq_or_imp]
        rw [eCore_sat I he, eCores_sat I hes]
      · cases h

/-- Desugar and convert the whole ontology. -/
def desugarAll : List Axiom → Option (List ECore)
  | [] => some []
  | ax :: axs =>
      match desugar ax, desugarAll axs with
      | some ks, some rest => (eCores ks).map (· ++ rest)
      | _, _ => none

theorem desugarAll_sat {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (N : List IRI) :
    ∀ {axs : List Axiom} {es : List ECore}, desugarAll axs = some es →
      ((∀ ax ∈ axs, I.sat N ax) ↔ ∀ e ∈ es, satE I e)
  | [], es, h => by simp [desugarAll] at h; subst h; simp
  | ax :: axs, es, h => by
      simp only [desugarAll] at h
      split at h
      · rename_i ks rest hks hrest
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨es', hes', rfl⟩ := h
        simp only [List.mem_cons, forall_eq_or_imp, List.mem_append]
        rw [desugar_sat I N hks, eCores_sat I hes', desugarAll_sat I N hrest]
        constructor
        · rintro ⟨h1, h2⟩ e (he | he)
          · exact h1 e he
          · exact h2 e he
        · intro h
          exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
      · cases h

/-! ## Subexpressions and the universes -/

mutual
def subexprs : ELExpr → List ELExpr
  | .and cs => .and cs :: subexprsL cs
  | .some r c => .some r c :: subexprs c
  | e => [e]
def subexprsL : List ELExpr → List ELExpr
  | [] => []
  | c :: cs => subexprs c ++ subexprsL cs
end

theorem mem_subexprs_self (e : ELExpr) : e ∈ subexprs e := by
  cases e <;> simp [subexprs]

theorem subexprs_sub_L {c : ELExpr} : ∀ {cs : List ELExpr}, c ∈ cs →
    ∀ F ∈ subexprs c, F ∈ subexprsL cs
  | [], h, _, _ => by cases h
  | d :: ds, h, F, hF => by
      simp only [subexprsL, List.mem_append]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hF
      · exact Or.inr (subexprs_sub_L h F hF)

mutual
theorem subexprs_trans : ∀ (E : ELExpr) {F G : ELExpr},
    F ∈ subexprs E → G ∈ subexprs F → G ∈ subexprs E
  | .and cs, F, G, hF, hG => by
      simp only [subexprs, List.mem_cons] at hF ⊢
      rcases hF with rfl | hF
      · simpa [subexprs] using hG
      · exact Or.inr (subexprsL_trans cs hF hG)
  | .some r c, F, G, hF, hG => by
      simp only [subexprs, List.mem_cons] at hF ⊢
      rcases hF with rfl | hF
      · simpa [subexprs] using hG
      · exact Or.inr (subexprs_trans c hF hG)
  | .cls _, F, G, hF, hG | .thing, F, G, hF, hG | .nothing, F, G, hF, hG => by
      simp only [subexprs, List.mem_singleton] at hF; subst hF; exact hG
theorem subexprsL_trans : ∀ (cs : List ELExpr) {F G : ELExpr},
    F ∈ subexprsL cs → G ∈ subexprs F → G ∈ subexprsL cs
  | [], F, G, hF, _ => by simp [subexprsL] at hF
  | c :: cs, F, G, hF, hG => by
      simp only [subexprsL, List.mem_append] at hF ⊢
      rcases hF with hF | hF
      · exact Or.inl (subexprs_trans c hF hG)
      · exact Or.inr (subexprsL_trans cs hF hG)
end

theorem child_and {E : ELExpr} {cs : List ELExpr} (h : .and cs ∈ subexprs E) {c : ELExpr}
    (hc : c ∈ cs) : c ∈ subexprs E :=
  subexprs_trans E h (by
    simp only [subexprs, List.mem_cons]
    exact Or.inr (subexprs_sub_L hc c (mem_subexprs_self c)))

theorem child_some {E : ELExpr} {r : IRI} {c : ELExpr} (h : .some r c ∈ subexprs E) :
    c ∈ subexprs E :=
  subexprs_trans E h (by
    simp only [subexprs, List.mem_cons]
    exact Or.inr (mem_subexprs_self c))

def coreExprs : ECore → List ELExpr
  | .sub c d => subexprs c ++ subexprs d
  | .role _ _ => []

/-- Suffixes of length at least two (Rust's fresh chain roles). -/
def longSuffixes : List IRI → List (List IRI)
  | a :: b :: t => (a :: b :: t) :: longSuffixes (b :: t)
  | _ => []

def coreRoles : ECore → List (List IRI)
  | .sub _ _ => []
  | .role rs s => [s] :: (rs.map fun r => [r]) ++ longSuffixes rs.tail

def exprRoles : ELExpr → List (List IRI)
  | .some r _ => [[r]]
  | _ => []

theorem longSuffixes_spec : ∀ {M L : List IRI}, L ∈ longSuffixes M →
    ∃ a b t, L = a :: b :: t ∧ a ∈ M ∧ b ∈ M ∧ (t = [] ∨ (b :: t) ∈ longSuffixes M)
  | a :: b :: t, L, h => by
      simp only [longSuffixes, List.mem_cons] at h
      rcases h with rfl | h
      · refine ⟨a, b, t, rfl, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        cases t with
        | nil => exact Or.inl rfl
        | cons c t => exact Or.inr (by simp [longSuffixes])
      · obtain ⟨a', b', t', rfl, ha, hb, ht⟩ := longSuffixes_spec h
        refine ⟨a', b', t', rfl, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, ?_⟩
        rcases ht with ht | ht
        · exact Or.inl ht
        · exact Or.inr (by simp only [longSuffixes, List.mem_cons]; exact Or.inr ht)
  | [], L, h | [_], L, h => by simp [longSuffixes] at h

/-! ## The clausification -/

section Clausify

variable (U : List ELExpr) (RU : List (List IRI))

def defClauses (e : ELExpr) : List FCL :=
  let k := U.idxOf e
  match e with
  | .cls _ => []
  | .thing => [⟨[], [C k vx]⟩]
  | .nothing => [⟨[C k vx], []⟩]
  | .and cs =>
      cs.map (fun c => ⟨[C k vx], [C (U.idxOf c) vx]⟩) ++
        [⟨(cs.map U.idxOf).map (C · vx), [C k vx]⟩]
  | .some r c =>
      [⟨[C k vx], [R (RU.idxOf [r]) vx (.app k vx)]⟩,
       ⟨[C k vx], [C (U.idxOf c) (.app k vx)]⟩,
       ⟨[R (RU.idxOf [r]) vx vy, C (U.idxOf c) vy], [C k vx]⟩]

def coreClauses : ECore → List FCL
  | .sub c d => [⟨[C (U.idxOf c) vx], [C (U.idxOf d) vx]⟩]
  | .role [] s => [⟨[], [R (RU.idxOf [s]) vx vx]⟩]
  | .role [r] s => [⟨[R (RU.idxOf [r]) vx vy], [R (RU.idxOf [s]) vx vy]⟩]
  | .role (r :: rest) s => [⟨[R (RU.idxOf [r]) vx vy, R (RU.idxOf rest) vy vz], [R (RU.idxOf [s]) vx vz]⟩]

def chainDef : List IRI → List FCL
  | a :: b :: t =>
      [⟨[R (RU.idxOf [a]) vx vy, R (RU.idxOf (b :: t)) vy vz], [R (RU.idxOf (a :: b :: t)) vx vz]⟩]
  | _ => []

end Clausify

/-- The result of the clausification. -/
structure KMClauses where
  cores : List ECore
  U : List ELExpr
  RU : List (List IRI)
  clauses : List FCL

def univ (requested : List IRI) (es : List ECore) : List ELExpr :=
  (requested.map ELExpr.cls ++ es.flatMap coreExprs).dedup

def runiv (U : List ELExpr) (es : List ECore) : List (List IRI) :=
  (es.flatMap coreRoles ++ U.flatMap exprRoles).dedup

/-- **KM's EL clausification** (`none` outside the EL fragment). Concept `k` is
`U[k]` (a named class or the definer of that expression), role `k` is the
chain `RU[k]`, the Skolem function of the definer `k` is `k`. -/
def kmClausify (O : Ontology) (requested : List IRI) : Option KMClauses :=
  (desugarAll O.axioms).map fun es =>
    let U := univ requested es
    let RU := runiv U es
    { cores := es, U := U, RU := RU,
      clauses := U.flatMap (defClauses U RU) ++ es.flatMap (coreClauses U RU) ++
        RU.flatMap (chainDef RU) }

/-! ## Bookkeeping -/

theorem getElem?_idxOf {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α}, a ∈ l → l[l.idxOf a]? = some a
  | b :: l, a, h => by
      rw [List.idxOf_cons]
      by_cases hab : b = a
      · subst hab; simp
      · have ha : a ∈ l := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hab
          · exact h
        simp [beq_false_of_ne hab, getElem?_idxOf ha]

section Closure

variable {req : List IRI} {es : List ECore}

theorem mem_univ {e : ELExpr} :
    e ∈ univ req es ↔ e ∈ req.map ELExpr.cls ∨ ∃ k ∈ es, e ∈ coreExprs k := by
  simp [univ, List.mem_flatMap]

theorem univ_nodup : (univ req es).Nodup := List.nodup_dedup _

theorem runiv_nodup {U : List ELExpr} : (runiv U es).Nodup := List.nodup_dedup _

theorem cls_mem_univ {a : IRI} (ha : a ∈ req) : ELExpr.cls a ∈ univ req es :=
  mem_univ.mpr (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))

theorem core_sub_mem {c d : ELExpr} (h : ECore.sub c d ∈ es) :
    c ∈ univ req es ∧ d ∈ univ req es :=
  ⟨mem_univ.mpr (Or.inr ⟨_, h, List.mem_append_left _ (mem_subexprs_self c)⟩),
    mem_univ.mpr (Or.inr ⟨_, h, List.mem_append_right _ (mem_subexprs_self d)⟩)⟩

theorem coreExprs_closed {k : ECore} {e : ELExpr} (he : e ∈ coreExprs k)
    (child : ∀ {E}, e ∈ subexprs E → ∀ {F}, F ∈ subexprs E → F ∈ coreExprs k → True) :
    True := trivial

theorem univ_and {cs : List ELExpr} (h : ELExpr.and cs ∈ univ req es) {c : ELExpr}
    (hc : c ∈ cs) : c ∈ univ req es := by
  rcases mem_univ.mp h with h | ⟨k, hk, he⟩
  · simp at h
  · refine mem_univ.mpr (Or.inr ⟨k, hk, ?_⟩)
    cases k with
    | sub c₀ d₀ =>
        simp only [coreExprs, List.mem_append] at he ⊢
        rcases he with he | he
        · exact Or.inl (child_and he hc)
        · exact Or.inr (child_and he hc)
    | role _ _ => simp [coreExprs] at he

theorem univ_some {r : IRI} {c : ELExpr} (h : ELExpr.some r c ∈ univ req es) :
    c ∈ univ req es := by
  rcases mem_univ.mp h with h | ⟨k, hk, he⟩
  · simp at h
  · refine mem_univ.mpr (Or.inr ⟨k, hk, ?_⟩)
    cases k with
    | sub c₀ d₀ =>
        simp only [coreExprs, List.mem_append] at he ⊢
        rcases he with he | he
        · exact Or.inl (child_some he)
        · exact Or.inr (child_some he)
    | role _ _ => simp [coreExprs] at he

theorem runiv_some {U : List ELExpr} {r : IRI} {c : ELExpr} (h : ELExpr.some r c ∈ U) :
    [r] ∈ runiv U es := by
  simp only [runiv, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨_, h, by simp [exprRoles]⟩

theorem runiv_core {U : List ELExpr} {rs : List IRI} {s : IRI} (h : ECore.role rs s ∈ es) :
    [s] ∈ runiv U es ∧ (∀ r ∈ rs, [r] ∈ runiv U es) ∧
      ∀ L ∈ longSuffixes rs.tail, L ∈ runiv U es := by
  simp only [runiv, List.mem_dedup, List.mem_append, List.mem_flatMap]
  refine ⟨Or.inl ⟨_, h, by simp [coreRoles]⟩, fun r hr => Or.inl ⟨_, h, ?_⟩,
    fun L hL => Or.inl ⟨_, h, ?_⟩⟩
  · simp only [coreRoles]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · simp only [coreRoles]
    exact List.mem_append_right _ hL

theorem tail_mem_runiv {U : List ELExpr} {rs : List IRI} {s : IRI} (h : ECore.role rs s ∈ es)
    {r b : IRI} {t : List IRI} (hrs : rs = r :: b :: t) : (b :: t) ∈ runiv U es := by
  obtain ⟨_, hsing, hlong⟩ := runiv_core (U := U) h
  subst hrs
  cases t with
  | nil => exact hsing b (by simp)
  | cons c t => exact hlong _ (by simp [longSuffixes])

theorem runiv_chain {U : List ELExpr} {L : List IRI} (hL : L ∈ runiv U es) {a b : IRI}
    {t : List IRI} (hLe : L = a :: b :: t) :
    [a] ∈ runiv U es ∧ (b :: t) ∈ runiv U es := by
  have hL' := hL
  simp only [runiv, List.mem_dedup, List.mem_append, List.mem_flatMap] at hL'
  rcases hL' with ⟨k, hk, hLk⟩ | ⟨e, _, hLe'⟩
  · cases k with
    | sub _ _ => simp [coreRoles] at hLk
    | role rs s =>
        simp only [coreRoles, List.mem_cons, List.mem_append, List.mem_map] at hLk
        rcases hLk with (rfl | ⟨r, _, rfl⟩) | hLk
        · simp at hLe
        · simp at hLe
        · obtain ⟨a', b', t', hEq, ha, hb, ht⟩ := longSuffixes_spec hLk
          rw [hLe] at hEq
          simp only [List.cons.injEq] at hEq
          obtain ⟨rfl, rfl, rfl⟩ := hEq
          obtain ⟨_, hsing, hlong⟩ := runiv_core (U := U) hk
          refine ⟨hsing _ (List.mem_of_mem_tail ha), ?_⟩
          rcases ht with rfl | ht
          · exact hsing _ (List.mem_of_mem_tail hb)
          · exact hlong _ ht
  · cases e <;> simp [exprRoles] at hLe' <;> subst hLe' <;> simp at hLe

end Closure

/-! ## Direction 1: an OWL model gives a model of the clauses -/

section ToClauses

variable {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom)

attribute [local instance] Classical.propDecidable

/-- The Skolem witness of the definer `e = ∃r.c` at `v`. -/
noncomputable def skolem : Option ELExpr → Dom → Dom
  | some (.some r c), v =>
      if h : ∃ w, I.role r v w ∧ I.ext (toCE c) w then Classical.choose h else v
  | _, v => v

noncomputable def modelOf [inst : Nonempty Dom] (U : List ELExpr) (RU : List (List IRI)) :
    TModel Dom where
  conc k v := ∃ e, U[k]? = some e ∧ I.ext (toCE e) v
  rol k u w := ∃ L, RU[k]? = some L ∧ I.chain (L.map .named) u w
  const _ := Classical.choice inst
  fn k v := skolem I U[k]? v

variable [Nonempty Dom] {U : List ELExpr} {RU : List (List IRI)}

theorem modelOf_conc (hU : U.Nodup) {e : ELExpr} (he : e ∈ U) (v : Dom) :
    (modelOf I U RU).conc (U.idxOf e) v ↔ I.ext (toCE e) v := by
  have := hU
  simp [modelOf, getElem?_idxOf he]

theorem modelOf_rol {L : List IRI} (hL : L ∈ RU) (u w : Dom) :
    (modelOf I U RU).rol (RU.idxOf L) u w ↔ I.chain (L.map .named) u w := by
  simp [modelOf, getElem?_idxOf hL]

theorem chain_named_single (r : IRI) (u w : Dom) :
    I.chain ([r].map ObjProp.named) u w ↔ I.role r u w := by
  simp [Interp.chain, Interp.prop]

theorem modelOf_valid {req : List IRI} {es : List ECore}
    (hsat : ∀ e ∈ es, satE I e) :
    ∀ cl ∈ (univ req es).flatMap (defClauses (univ req es) (runiv (univ req es) es)) ++
        es.flatMap (coreClauses (univ req es) (runiv (univ req es) es)) ++
        (runiv (univ req es) es).flatMap (chainDef (runiv (univ req es) es)),
      valid (modelOf I (univ req es) (runiv (univ req es) es)) cl := by
  set U := univ req es with hUdef
  set RU := runiv U es with hRUdef
  have hU : U.Nodup := univ_nodup
  set M := modelOf I U RU
  intro cl hcl
  simp only [List.mem_append, List.mem_flatMap] at hcl
  rcases hcl with (⟨e, he, hcl⟩ | ⟨k, hk, hcl⟩) | ⟨L, hL, hcl⟩
  · -- definer clauses
    cases e with
    | cls a => simp [defClauses] at hcl
    | thing =>
        simp only [defClauses, List.mem_singleton] at hcl; subst hcl
        have := (valid_conj M [] (U.idxOf .thing)).mpr (fun v _ =>
          (modelOf_conc I hU he v).mpr ((ext_thing' _ _).mpr trivial))
        simpa using this
    | nothing =>
        simp only [defClauses, List.mem_singleton] at hcl; subst hcl
        exact (valid_bot M _).mpr fun v hv =>
          (ext_nothing' I v).mp (by simpa [toCE] using (modelOf_conc I hU he v).mp hv)
    | and cs =>
        simp only [defClauses, List.mem_append, List.mem_map, List.mem_singleton] at hcl
        rcases hcl with ⟨c, hc, rfl⟩ | rfl
        · refine (valid_sub M _ _).mpr fun v hv => ?_
          have h1 := (ext_toCE_and I cs v).mp ((modelOf_conc I hU he v).mp hv) c hc
          exact (modelOf_conc I hU (univ_and he hc) v).mpr h1
        · refine (valid_conj M _ _).mpr fun v hv => ?_
          refine (modelOf_conc I hU he v).mpr ((ext_toCE_and I cs v).mpr fun c hc => ?_)
          exact (modelOf_conc I hU (univ_and he hc) v).mp (hv _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
    | some r c =>
        have hc := univ_some he
        have hr : [r] ∈ RU := runiv_some he
        have hfn : ∀ v, M.fn (U.idxOf (.some r c)) v = skolem I (some (.some r c)) v := by
          intro v; simp [M, modelOf, getElem?_idxOf he]
        simp only [defClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl
        · refine (valid_roleHalf M _ _ _).mpr fun v hv => ?_
          have hex := (ext_toCE_some I r c v).mp ((modelOf_conc I hU he v).mp hv)
          rw [hfn, modelOf_rol I hr, chain_named_single]
          simp only [skolem, dif_pos hex]
          exact (Classical.choose_spec hex).1
        · refine (valid_fillerHalf M _ _ _).mpr fun v hv => ?_
          have hex := (ext_toCE_some I r c v).mp ((modelOf_conc I hU he v).mp hv)
          rw [hfn, modelOf_conc I hU hc]
          simp only [skolem, dif_pos hex]
          exact (Classical.choose_spec hex).2
        · refine (valid_exLeft M _ _ _).mpr fun u w hr' hc' => ?_
          rw [modelOf_rol I hr, chain_named_single] at hr'
          exact (modelOf_conc I hU he u).mpr ((ext_toCE_some I r c u).mpr
            ⟨w, hr', (modelOf_conc I hU hc w).mp hc'⟩)
  · -- core clauses
    have hs := hsat k hk
    cases k with
    | sub c d =>
        obtain ⟨hc, hd⟩ := core_sub_mem (req := req) hk
        simp only [coreClauses, List.mem_singleton] at hcl; subst hcl
        exact (valid_sub M _ _).mpr fun v hv =>
          (modelOf_conc I hU hd v).mpr (hs v ((modelOf_conc I hU hc v).mp hv))
    | role rs s =>
        obtain ⟨hsing_s, hsing, _⟩ := runiv_core (U := U) hk
        match rs, hk, hs, hsing, hcl with
        | [], _, hs, _, hcl =>
            simp only [coreClauses, List.mem_singleton] at hcl; subst hcl
            refine (valid_refl M _).mpr fun u => ?_
            rw [modelOf_rol I hsing_s, chain_named_single]
            exact hs u u (by simp [Interp.chain])
        | [r], _, hs, hsing, hcl =>
            simp only [coreClauses, List.mem_singleton] at hcl; subst hcl
            refine (valid_roleSub M _ _).mpr fun u w h1 => ?_
            rw [modelOf_rol I (hsing r (by simp)), chain_named_single] at h1
            rw [modelOf_rol I hsing_s, chain_named_single]
            exact hs u w ((chain_named_single I r u w).mpr h1)
        | r :: b :: t, hk, hs, hsing, hcl =>
            simp only [coreClauses, List.mem_singleton] at hcl; subst hcl
            have hrest := tail_mem_runiv (U := U) hk rfl
            refine (valid_chain M _ _ _).mpr fun u v w h1 h2 => ?_
            rw [modelOf_rol I (hsing r (by simp)), chain_named_single] at h1
            rw [modelOf_rol I hrest] at h2
            rw [modelOf_rol I hsing_s, chain_named_single]
            exact hs u w ((chain_cons I _ _ u w).mpr ⟨v, h1, h2⟩)
  · -- chain role definitions
    match L, hL, hcl with
    | a :: b :: t, hL, hcl =>
        obtain ⟨ha, hbt⟩ := runiv_chain hL rfl
        simp only [chainDef, List.mem_singleton] at hcl; subst hcl
        refine (valid_chain M _ _ _).mpr fun u v w h1 h2 => ?_
        rw [modelOf_rol I ha, chain_named_single] at h1
        rw [modelOf_rol I hbt] at h2
        rw [modelOf_rol I hL]
        exact (chain_cons I _ _ u w).mpr ⟨v, h1, h2⟩
    | [], _, hcl | [_], _, hcl => simp [chainDef] at hcl

end ToClauses

/-! ## Direction 2: a model of the clauses gives an OWL model -/

section FromClauses

variable {Dom : Type} (M : TModel Dom) {req : List IRI} {es : List ECore}

/-- The OWL interpretation read off a clause model. -/
def interpOf (U : List ELExpr) (RU : List (List IRI)) (fallback : Dom) :
    Interp DatatypeMap.trivial Dom where
  cls a v := M.conc (U.idxOf (.cls a)) v
  role r u w := M.rol (RU.idxOf [r]) u w
  ind _ := fallback
  dprop _ _ _ := False
  dtype _ _ := True

variable (hvalid : ∀ cl ∈ (univ req es).flatMap (defClauses (univ req es) (runiv (univ req es) es)) ++
        es.flatMap (coreClauses (univ req es) (runiv (univ req es) es)) ++
        (runiv (univ req es) es).flatMap (chainDef (runiv (univ req es) es)),
      valid M cl)
include hvalid

theorem def_valid {e : ELExpr} (he : e ∈ univ req es) {cl : FCL}
    (hcl : cl ∈ defClauses (univ req es) (runiv (univ req es) es) e) : valid M cl :=
  hvalid cl (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨e, he, hcl⟩)))

theorem ext_interpOf (fallback : Dom) :
    ∀ (e : ELExpr), e ∈ univ req es → ∀ v,
      (interpOf M (univ req es) (runiv (univ req es) es) fallback).ext (toCE e) v ↔
        M.conc ((univ req es).idxOf e) v
  | .cls a, _, v => by simp only [toCE, ext_cls']; rfl
  | .thing, he, v => by
      have h := def_valid M hvalid he (e := .thing) (List.mem_singleton_self _)
      have h' := (valid_conj M [] _).mp (by simpa using h) v (by simp)
      simp only [toCE, ext_thing', true_iff]
      exact h'
  | .nothing, he, v => by
      have h := (valid_bot M _).mp (def_valid M hvalid he (e := .nothing) (List.mem_singleton_self _)) v
      simp only [toCE, ext_nothing', false_iff]
      exact h
  | .and cs, he, v => by
      rw [ext_toCE_and]
      have ih : ∀ c ∈ cs, ((interpOf M (univ req es) (runiv (univ req es) es) fallback).ext
          (toCE c) v ↔ M.conc ((univ req es).idxOf c) v) := fun c hc =>
        ext_interpOf fallback c (univ_and he hc) v
      constructor
      · intro hall
        have h := (valid_conj M _ _).mp (def_valid M hvalid he (e := .and cs)
          (List.mem_append_right _ (List.mem_singleton_self _))) v
        apply h
        intro a ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        exact (ih c hc).mp (hall c hc)
      · intro hk c hc
        have h := (valid_sub M _ _).mp (def_valid M hvalid he (e := .and cs)
          (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))) v hk
        exact (ih c hc).mpr h
  | .some r c, he, v => by
      rw [ext_toCE_some]
      have hc := univ_some he
      have ih := fun w => ext_interpOf fallback c hc w
      have hrole := (valid_roleHalf M ((univ req es).idxOf (.some r c))
        ((runiv (univ req es) es).idxOf [r]) ((univ req es).idxOf (.some r c))).mp
        (def_valid M hvalid he (e := .some r c) (by simp [defClauses]))
      have hfill := (valid_fillerHalf M ((univ req es).idxOf (.some r c))
        ((univ req es).idxOf c) ((univ req es).idxOf (.some r c))).mp
        (def_valid M hvalid he (e := .some r c) (by simp [defClauses]))
      have hleft := (valid_exLeft M ((runiv (univ req es) es).idxOf [r])
        ((univ req es).idxOf c) ((univ req es).idxOf (.some r c))).mp
        (def_valid M hvalid he (e := .some r c) (by simp [defClauses]))
      constructor
      · rintro ⟨w, hw, hcw⟩
        exact hleft v w hw ((ih w).mp hcw)
      · intro hk
        exact ⟨_, hrole v hk, (ih _).mpr (hfill v hk)⟩
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

theorem chain_interpOf (fallback : Dom) :
    ∀ (L : List IRI), L ∈ runiv (univ req es) es → L ≠ [] → ∀ u w,
      (interpOf M (univ req es) (runiv (univ req es) es) fallback).chain (L.map .named) u w →
        M.rol ((runiv (univ req es) es).idxOf L) u w
  | [], _, h, _, _, _ => absurd rfl h
  | [a], _, _, u, w, hc => by
      simp only [List.map, Interp.chain, Interp.prop] at hc
      obtain ⟨y, hy, rfl⟩ := hc
      exact hy
  | a :: b :: t, hL, _, u, w, hc => by
      obtain ⟨_, hbt⟩ := runiv_chain hL rfl
      obtain ⟨v, h1, h2⟩ := (chain_cons _ _ _ u w).mp hc
      have h2' := chain_interpOf fallback (b :: t) hbt (by simp) v w h2
      have hdef := (valid_chain M ((runiv (univ req es) es).idxOf [a])
        ((runiv (univ req es) es).idxOf (b :: t)) ((runiv (univ req es) es).idxOf (a :: b :: t))).mp
        (hvalid _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hL, by simp [chainDef]⟩)))
      exact hdef u v w h1 h2'

theorem interpOf_sat (fallback : Dom) :
    ∀ e ∈ es, satE (interpOf M (univ req es) (runiv (univ req es) es) fallback) e := by
  intro k hk
  have hcore : ∀ cl, cl ∈ coreClauses (univ req es) (runiv (univ req es) es) k → valid M cl :=
    fun _ hcl => hvalid _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, hk, hcl⟩)))
  cases k with
  | sub c d =>
      obtain ⟨hc, hd⟩ := core_sub_mem (req := req) hk
      intro v hv
      rw [ext_interpOf M hvalid fallback c hc] at hv
      rw [ext_interpOf M hvalid fallback d hd]
      exact (valid_sub M _ _).mp (hcore _ (by simp [coreClauses])) v hv
  | role rs s =>
      intro u w hc
      show M.rol _ u w
      match rs, hk, hcore, hc with
      | [], _, hcore, hc =>
          simp only [List.map, Interp.chain] at hc
          subst hc
          exact (valid_refl M _).mp (hcore _ (by simp [coreClauses])) u
      | [r], _, hcore, hc =>
          simp only [List.map, Interp.chain, Interp.prop] at hc
          obtain ⟨y, hy, rfl⟩ := hc
          exact (valid_roleSub M _ _).mp (hcore _ (by simp [coreClauses])) u y hy
      | r :: b :: t, hk, hcore, hc =>
          have hbt := tail_mem_runiv (U := univ req es) hk rfl
          obtain ⟨v, h1, h2⟩ := (chain_cons _ _ _ u w).mp hc
          have h2' := chain_interpOf M hvalid fallback (b :: t) hbt (by simp) v w h2
          exact (valid_chain M _ _ _).mp (hcore _ (by simp [coreClauses])) u v w h1 h2'

end FromClauses

/-! ## Exactness of the clausification -/

/-- **KM's clausification preserves the classification.** For requested
classes `a`, `b`: the clauses entail `a ⊑ b` (over every first-order model
with Skolem functions) iff the OWL ontology does under the direct semantics. -/
theorem kmClausify_entails_iff {O : Ontology} {requested : List IRI} {K : KMClauses}
    (h : kmClausify O requested = some K) {a b : IRI} (ha : a ∈ requested) (hb : b ∈ requested) :
    Entails K.clauses (K.U.idxOf (.cls a)) (K.U.idxOf (.cls b)) ↔ OWL.EntailsSub O a b := by
  unfold kmClausify at h
  rcases hd : desugarAll O.axioms with _ | es
  · simp [hd] at h
  · simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    have hU : (univ requested es).Nodup := univ_nodup
    constructor
    · intro hent DM Dom _ I hI x hx
      have hsat : ∀ e ∈ es, satE I e := (desugarAll_sat I O.namedIndividuals hd).mp hI
      have hv := modelOf_valid I (req := requested) hsat
      have := hent Dom (modelOf I (univ requested es) (runiv (univ requested es) es)) hv x
      rw [modelOf_conc I hU (cls_mem_univ ha), modelOf_conc I hU (cls_mem_univ hb)] at this
      have hb' := this (by simpa [toCE, ext_cls'] using hx)
      simpa [toCE, ext_cls'] using hb'
    · intro hent Dom M hvalid x hx
      let J := interpOf M (univ requested es) (runiv (univ requested es) es) x
      have hJ : OWL.Model O J :=
        (desugarAll_sat J O.namedIndividuals hd).mpr (interpOf_sat M hvalid x)
      have := @hent DatatypeMap.trivial Dom ⟨x⟩ J hJ x
      have hbJ := (ext_interpOf M hvalid x (.cls b) (cls_mem_univ hb) x)
      have haJ := (ext_interpOf M hvalid x (.cls a) (cls_mem_univ ha) x)
      simp only [toCE, ext_cls'] at hbJ haJ
      exact hbJ.mp (this (haJ.mpr hx))

#print axioms kmClausify_entails_iff

/-! ## End to end through KM's own translation -/

open ContextCalculus.ELAlgorithm (clauseELClassify clauseELBit clauseELClassify_exact)
open ContextCalculus.ELCommonSourceRecognizer (RecognizedEL)
open ContextCalculus.ELWorklist (WS)

/-- The pipeline of the Rust EL route on Lean OWL syntax: KM clausification
(`normalise.rs`), clause recognition (`to_nf`), the worklist (`run_inner`)
and the readout. -/
def kmClassify (O : Ontology) (requested : List IRI) :
    Option (KMClauses × RecognizedEL × WS) :=
  match kmClausify O requested with
  | none => none
  | some K =>
      match clauseELClassify (requested.map fun a => K.U.idxOf (.cls a)) K.clauses with
      | none => none
      | some (R, ws) => some (K, R, ws)

/-- **End-to-end exactness through KM's translation.** Whenever the pipeline
answers, every published bit between requested classes is OWL 2
direct-semantics subsumption. -/
theorem kmClassify_exact {O : Ontology} {requested : List IRI} {K : KMClauses}
    {R : RecognizedEL} {ws : WS} (h : kmClassify O requested = some (K, R, ws))
    {a b : IRI} (ha : a ∈ requested) (hb : b ∈ requested) :
    clauseELBit (requested.map fun a => K.U.idxOf (.cls a)) R
        (K.U.idxOf (.cls a)) (K.U.idxOf (.cls b)) = true ↔ OWL.EntailsSub O a b := by
  unfold kmClassify at h
  split at h
  · cases h
  · rename_i K' hK
    split at h
    · cases h
    · rename_i R' ws' hR
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [(clauseELClassify_exact hR).2.1 (List.mem_map.mpr ⟨a, ha, rfl⟩)
        (List.mem_map.mpr ⟨b, hb, rfl⟩)]
      exact kmClausify_entails_iff hK ha hb

#print axioms kmClassify_exact

end ContextCalculus.ELKMClausify
