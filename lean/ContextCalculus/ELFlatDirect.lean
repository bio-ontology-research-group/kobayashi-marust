import ContextCalculus.ELAcyclicNF1
import ContextCalculus.OWL.Fragment

/-!
# The flat direct route (`orchestrate/flat_nf1.rs::classify_reader`)

The direct classifier for giant flat taxonomies accepts, line by line:
named `SubClassOf(A B)` edges, the valid built-ins `A ⊑ owl:Thing` and
`owl:Nothing ⊑ A`, disjointness (`DisjointClasses` over named classes,
`A ⊑ ¬B`, `A ⊓ B ⊑ ⊥`), existential leaves `A ⊑ ∃r.B`, positive role axioms
and declarations. It declines when a disjoint pair has a common descendant
(reverse reachability of both operands), and otherwise publishes, for every
class, the classes reached from it by a depth-first search that marks the
source first (so `A ⊑ A` is never printed).

This module states that fragment on Lean OWL syntax (`flatItem`), models the
search (`dfs`, proved terminating and equal to strict reachability) and the
inertness check, and proves the published pairs exact under the OWL 2 direct
semantics (`flatDirect_exact`): leaves, role axioms and inert disjointness
cannot add a named-class consequence, which a model with the full relation on
every role and `C(x) ⇔ x ⊑* C` witnesses.
-/

namespace ContextCalculus.ELFlatDirect

open ContextCalculus
open ContextCalculus.OWL
open ContextCalculus.ELCompletion (FlatReach)

/-! ## Depth-first reachability (Rust: one `stack`/`seen` pass per subject) -/

section DFS

variable {α : Type} [DecidableEq α]

/-- Successors of `c`. -/
def succs (E : List (α × α)) (c : α) : List α :=
  E.filterMap fun e => if e.1 = c then some e.2 else none

theorem mem_succs {E : List (α × α)} {c s : α} : s ∈ succs E c ↔ (c, s) ∈ E := by
  simp only [succs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, h, he⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  · intro h
    exact ⟨(c, s), h, by simp⟩

/-- Strict reachability. -/
inductive Plus (E : List (α × α)) : α → α → Prop where
  | base {x t : α} : (x, t) ∈ E → Plus E x t
  | step {x s t : α} : (x, s) ∈ E → Plus E s t → Plus E x t

theorem Plus.snoc {E : List (α × α)} {x m t : α} (h : Plus E x m) (he : (m, t) ∈ E) :
    Plus E x t := by
  induction h with
  | base h₁ => exact .step h₁ (.base he)
  | step h₁ _ ih => exact .step h₁ (ih he)

theorem flatReach_iff {E : List (α × α)} {x t : α} :
    FlatReach E x t ↔ x = t ∨ Plus E x t := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | step _ he ih =>
        rcases ih with rfl | hp
        · exact Or.inr (.base he)
        · exact Or.inr (hp.snoc he)
  · have pre : ∀ {y z : α}, FlatReach E y z → ∀ {w}, (w, y) ∈ E → FlatReach E w z := by
      intro y z hyz
      induction hyz with
      | refl => intro w hw; exact .step (.refl _) hw
      | step _ he' ih' => intro w hw; exact .step (ih' hw) he'
    rintro (rfl | h)
    · exact .refl _
    · induction h with
      | base he => exact .step (.refl _) he
      | step he _ ih => exact pre ih he

/-- Rust's search: pop a node; skip it if seen, else mark it and push its
successors. -/
def dfs (E : List (α × α)) : Nat → List α → List α → List α
  | 0, vis, _ => vis
  | _ + 1, vis, [] => vis
  | n + 1, vis, v :: st =>
      if v ∈ vis then dfs E n vis st else dfs E n (v :: vis) (succs E v ++ st)

/-- Edges whose source is not yet visited (part of the termination measure). -/
def pending (E : List (α × α)) (vis : List α) : Nat :=
  (E.filter fun e => decide (e.1 ∉ vis)).length

theorem length_succs (E : List (α × α)) (v : α) :
    (succs E v).length = (E.filter fun e => decide (e.1 = v)).length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
      by_cases h : e.1 = v
      · simp [succs, List.filterMap_cons, h, List.filter_cons] at ih ⊢
        simpa [succs] using ih
      · simp [succs, List.filterMap_cons, h, List.filter_cons] at ih ⊢
        simpa [succs] using ih

theorem pending_visit (E : List (α × α)) {v : α} {vis : List α} (hv : v ∉ vis) :
    pending E (v :: vis) + (succs E v).length = pending E vis := by
  rw [length_succs]
  unfold pending
  induction E with
  | nil => rfl
  | cons e E ih =>
      by_cases h1 : e.1 = v
      · simp [List.filter_cons, h1, hv] at ih ⊢
        omega
      · by_cases h2 : e.1 ∈ vis
        · simp [List.filter_cons, h1, h2] at ih ⊢
          omega
        · simp [List.filter_cons, h1, h2] at ih ⊢
          omega

/-- Search invariant for source `src`. -/
structure DfsInv (E : List (α × α)) (src : α) (vis st : List α) : Prop where
  src_mem : src ∈ vis
  vis_sound : ∀ v ∈ vis, v = src ∨ Plus E src v
  st_sound : ∀ v ∈ st, Plus E src v
  closed : ∀ v ∈ vis, ∀ w, (v, w) ∈ E → w ∈ vis ∨ w ∈ st

theorem dfs_spec (E : List (α × α)) (src : α) :
    ∀ (n : Nat) {vis st : List α}, DfsInv E src vis st →
      st.length + pending E vis < n →
      DfsInv E src (dfs E n vis st) []
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, vis, [], hinv, _ => by simpa [dfs] using hinv
  | n + 1, vis, v :: st, hinv, hlt => by
      simp only [dfs]
      split
      · rename_i hv
        refine dfs_spec E src n ⟨hinv.src_mem, hinv.vis_sound,
          fun w hw => hinv.st_sound w (List.mem_cons_of_mem _ hw), ?_⟩ ?_
        · intro u hu w hw
          rcases hinv.closed u hu w hw with h | h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl hv
            · exact Or.inr h
        · simp only [List.length_cons] at hlt; omega
      · rename_i hv
        have hpv := hinv.st_sound v List.mem_cons_self
        refine dfs_spec E src n ⟨List.mem_cons_of_mem _ hinv.src_mem, ?_, ?_, ?_⟩ ?_
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Or.inr hpv
          · exact hinv.vis_sound u hu
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hpv.snoc (mem_succs.mp hw)
          · exact hinv.st_sound w (List.mem_cons_of_mem _ hw)
        · intro u hu w hw
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Or.inr (List.mem_append_left _ (mem_succs.mpr hw))
          · rcases hinv.closed u hu w hw with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (List.mem_append_right _ h)
        · have := pending_visit E hv
          simp only [List.length_cons, List.length_append] at hlt ⊢
          omega

/-- The classes Rust publishes above `src`: everything the search reaches
except `src` itself. -/
def reached (E : List (α × α)) (src : α) : List α :=
  (dfs E ((succs E src).length + pending E [src] + 1) [src] (succs E src)).filter
    fun v => decide (v ≠ src)

/-- **The search computes strict reachability.** -/
theorem mem_reached_iff (E : List (α × α)) (src t : α) :
    t ∈ reached E src ↔ t ≠ src ∧ Plus E src t := by
  have h0 : DfsInv E src [src] (succs E src) :=
    ⟨List.mem_singleton_self _, fun v hv => Or.inl (List.mem_singleton.mp hv),
      fun v hv => .base (mem_succs.mp hv),
      fun v hv w hw => by
        rw [List.mem_singleton.mp hv] at hw
        exact Or.inr (mem_succs.mpr hw)⟩
  have h := dfs_spec E src _ h0 (Nat.lt_succ_self _)
  simp only [reached, List.mem_filter, decide_eq_true_eq]
  generalize dfs E ((succs E src).length + pending E [src] + 1) [src] (succs E src) = vis at h ⊢
  have hcl : ∀ x, x ∈ vis → ∀ y, Plus E x y → y ∈ vis := by
    intro x hx y hp
    induction hp with
    | base he =>
        rcases h.closed _ hx _ he with h' | h'
        · exact h'
        · cases h'
    | step he _ ih =>
        rcases h.closed _ hx _ he with h' | h'
        · exact ih h'
        · cases h'
  constructor
  · rintro ⟨hv, hne⟩
    rcases h.vis_sound t hv with rfl | hp
    · exact absurd rfl hne
    · exact ⟨hne, hp⟩
  · rintro ⟨hne, hp⟩
    exact ⟨hcl src h.src_mem t hp, hne⟩

end DFS

/-! ## The accepted OWL fragment -/

/-- Pairs `(cs[i], cs[j])`, `i < j` (Rust's disjointness pairs). -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | a :: t => t.map (fun b => (a, b)) ++ pairsOf t

theorem pairwise_of_pairsOf {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ p ∈ pairsOf l, R p.1 p.2) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, pairwise_of_pairsOf fun p hp => ?_⟩
      · exact h (a, b) (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
      · exact h p (List.mem_append_right _ hp)

/-- Named-class operands of a class-expression list. -/
def allCls : List ClassExpr → Option (List IRI)
  | [] => some []
  | .cls a :: cs => (allCls cs).map (a :: ·)
  | _ :: _ => none

theorem allCls_spec : ∀ {cs : List ClassExpr} {as : List IRI}, allCls cs = some as →
    cs = as.map ClassExpr.cls
  | [], as, h => by simp [allCls] at h; subst h; rfl
  | .cls a :: cs, as, h => by
      simp only [allCls, Option.map_eq_some_iff] at h
      obtain ⟨as', h', rfl⟩ := h
      simp [allCls_spec h']
  | .thing :: _, _, h | .nothing :: _, _, h | .and _ :: _, _, h | .or _ :: _, _, h
  | .not _ :: _, _, h | .some _ _ :: _, _, h | .all _ _ :: _, _, h | .oneOf _ :: _, _, h
  | .hasValue _ _ :: _, _, h | .hasSelf _ :: _, _, h | .min _ _ _ :: _, _, h
  | .max _ _ _ :: _, _, h | .exact _ _ _ :: _, _, h | .dataSome _ _ :: _, _, h
  | .dataAll _ _ :: _, _, h | .dataHasValue _ _ :: _, _, h | .dataMin _ _ _ :: _, _, h
  | .dataMax _ _ _ :: _, _, h | .dataExact _ _ _ :: _, _, h => by simp [allCls] at h

/-- What one accepted axiom contributes. -/
inductive FlatItem where
  | edge (a b : IRI)
  | disj (pairs : List (IRI × IRI))
  | inert

def notBot (r : ObjProp) : Bool :=
  match r with
  | .bot => false
  | _ => true

/-- The axioms `classify_reader` accepts (`none`: decline). -/
def flatItem : Axiom → Option FlatItem
  | .subClassOf (.cls a) (.cls b) => some (.edge a b)
  | .subClassOf (.cls _) .thing => some .inert
  | .subClassOf .nothing (.cls _) => some .inert
  | .subClassOf (.cls a) (.not (.cls b)) => some (.disj [(a, b)])
  | .subClassOf (.and [.cls a, .cls b]) .nothing => some (.disj [(a, b)])
  | .subClassOf (.cls _) (.some r (.cls _)) => if notBot r then some .inert else none
  | .disjointClasses cs => (allCls cs).map fun as => .disj (pairsOf as)
  | .subObjectPropertyOf rs r =>
      if notBot r && rs.all notBot then some .inert else none
  | .equivalentObjectProperties rs => if rs.all notBot then some .inert else none
  | .inverseObjectProperties r s => if notBot r && notBot s then some .inert else none
  | .transitive r | .symmetric r | .reflexive r => if notBot r then some .inert else none
  | .declareClass _ | .declareObjectProperty _ => some .inert
  | _ => none

/-- Parse the whole ontology: edges and disjoint pairs, or decline. -/
def parse : List Axiom → Option (List (IRI × IRI) × List (IRI × IRI))
  | [] => some ([], [])
  | ax :: axs =>
      match flatItem ax, parse axs with
      | some (.edge a b), some (E, D) => some ((a, b) :: E, D)
      | some (.disj ps), some (E, D) => some (E, ps ++ D)
      | some .inert, some r => some r
      | _, _ => none

/-! ## Semantics of the fragment -/

/-- The countermodel: domain `IRI`, `C(x)` iff `x ⊑* C` in the edge graph,
every role the full relation. -/
def canonInterp (E : List (IRI × IRI)) : Interp DatatypeMap.trivial IRI where
  cls a x := FlatReach E x a
  role _ _ _ := True
  ind _ := ""
  dprop _ _ _ := False
  dtype _ _ := True

theorem prop_canon {E : List (IRI × IRI)} {r : ObjProp} (hr : notBot r = true) (x y : IRI) :
    (canonInterp E).prop r x y := by
  cases r <;> simp_all [notBot, Interp.prop, canonInterp]

/-- Every edge's source is in the edge list (used for inertness off the graph). -/
def nodesOf (E D : List (IRI × IRI)) : List IRI :=
  E.flatMap (fun e => [e.1, e.2]) ++ D.flatMap (fun p => [p.1, p.2])

theorem parse_sound {axs : List Axiom} {E D : List (IRI × IRI)}
    (h : parse axs = some (E, D)) :
    (∀ ax ∈ axs, ∃ it, flatItem ax = some it ∧
      match it with
      | .edge a b => (a, b) ∈ E
      | .disj ps => ∀ p ∈ ps, p ∈ D
      | .inert => True) := by
  induction axs generalizing E D with
  | nil => intro ax hax; cases hax
  | cons ax axs ih =>
      unfold parse at h
      split at h
      · rename_i a b E' D' hit hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hit, List.mem_cons_self⟩
        · obtain ⟨it, hit', hm⟩ := ih hrest x hx
          refine ⟨it, hit', ?_⟩
          cases it <;> simp_all
      · rename_i ps E' D' hit hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hit, fun p hp => List.mem_append_left _ hp⟩
        · obtain ⟨it, hit', hm⟩ := ih hrest x hx
          refine ⟨it, hit', ?_⟩
          cases it with
          | edge a b => exact hm
          | disj qs => exact fun p hp => List.mem_append_right _ (hm p hp)
          | inert => trivial
      · rename_i r hit hrest
        rcases r with ⟨E', D'⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hit, trivial⟩
        · exact ih hrest x hx
      · cases h

/-- Every parsed edge and disjoint pair comes from an axiom. -/
theorem parse_complete {axs : List Axiom} {E D : List (IRI × IRI)}
    (h : parse axs = some (E, D)) :
    (∀ e ∈ E, Axiom.subClassOf (.cls e.1) (.cls e.2) ∈ axs) := by
  induction axs generalizing E D with
  | nil => simp [parse] at h; obtain ⟨rfl, rfl⟩ := h; intro e he; cases he
  | cons ax axs ih =>
      unfold parse at h
      split at h
      · rename_i a b E' D' hit hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · have : ax = .subClassOf (.cls a) (.cls b) := by
            unfold flatItem at hit
            split at hit <;> simp_all
          exact this ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest e he)
      · rename_i ps E' D' hit hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact fun e he => List.mem_cons_of_mem _ (ih hrest e he)
      · rename_i r hit hrest
        rcases r with ⟨E', D'⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact fun e he => List.mem_cons_of_mem _ (ih hrest e he)
      · cases h

theorem ext_cls' {D : DatatypeMap} {Dom : Type} (I : Interp D Dom) (a : IRI) (x : Dom) :
    I.ext (.cls a) x ↔ I.cls a x := by rw [Interp.ext]

theorem ext_thing' {D : DatatypeMap} {Dom : Type} (I : Interp D Dom) (x : Dom) :
    I.ext .thing x ↔ True := by rw [Interp.ext]

theorem ext_nothing' {D : DatatypeMap} {Dom : Type} (I : Interp D Dom) (x : Dom) :
    I.ext .nothing x ↔ False := by rw [Interp.ext]

theorem ext_not' {D : DatatypeMap} {Dom : Type} (I : Interp D Dom) (c : ClassExpr) (x : Dom) :
    I.ext (.not c) x ↔ ¬ I.ext c x := by rw [Interp.ext]

theorem ext_and' {D : DatatypeMap} {Dom : Type} (I : Interp D Dom) (cs : List ClassExpr)
    (x : Dom) : I.ext (.and cs) x ↔ ∀ c ∈ cs, I.ext c x := by
  rw [Interp.ext]

theorem ext_some' {D : DatatypeMap} {Dom : Type} (I : Interp D Dom) (r : ObjProp)
    (c : ClassExpr) (x : Dom) : I.ext (.some r c) x ↔ ∃ y, I.prop r x y ∧ I.ext c y := by
  rw [Interp.ext]

/-- **The canonical interpretation is a model** of every accepted ontology
whose disjoint pairs have no common descendant. -/
theorem canon_model {O : Ontology} {E D : List (IRI × IRI)}
    (hparse : parse O.axioms = some (E, D))
    (hinert : ∀ p ∈ D, ∀ x, ¬ (FlatReach E x p.1 ∧ FlatReach E x p.2)) :
    Model O (canonInterp E) := by
  intro ax hax
  obtain ⟨it, hit, hm⟩ := parse_sound hparse ax hax
  have hcls : ∀ a x, (canonInterp E).ext (.cls a) x ↔ FlatReach E x a :=
    fun a x => ext_cls' _ a x
  unfold flatItem at hit
  split at hit
  all_goals first
    | (simp only [Option.some.injEq] at hit; subst hit)
    | skip
  · intro x hx
    rw [hcls] at hx ⊢
    exact .step hx hm
  · intro x _; exact (ext_thing' _ x).mpr trivial
  · intro x hx; exact absurd ((ext_nothing' _ x).mp hx) id
  · rename_i a b
    intro x hx
    rw [ext_not', hcls]
    rw [hcls] at hx
    exact fun hb => hinert (a, b) (hm _ List.mem_cons_self) x ⟨hx, hb⟩
  · rename_i a b
    intro x hx
    rw [ext_and'] at hx
    have ha := (hcls a x).mp (hx _ List.mem_cons_self)
    have hb := (hcls b x).mp (hx _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact absurd ⟨ha, hb⟩ (hinert (a, b) (hm _ List.mem_cons_self) x)
  · rename_i r b
    split at hit
    · rename_i hr
      intro x _
      rw [ext_some']
      exact ⟨b, prop_canon hr x b, (hcls b b).mpr (.refl _)⟩
    · cases hit
  · rename_i cs
    rcases hall : allCls cs with _ | as
    · simp [hall] at hit
    · simp only [hall, Option.map_some, Option.some.injEq] at hit
      subst hit
      have hcs := allCls_spec hall
      subst hcs
      show List.Pairwise _ _
      rw [List.pairwise_map]
      apply pairwise_of_pairsOf
      intro p hp x ⟨h1, h2⟩
      rw [hcls] at h1 h2
      exact hinert p (hm p hp) x ⟨h1, h2⟩
  · rename_i rs r
    split at hit
    · rename_i hr
      simp only [Bool.and_eq_true] at hr
      intro x y _
      exact prop_canon hr.1 x y
    · cases hit
  · rename_i rs
    split at hit
    · rename_i hr
      intro r _ s hs x y _
      exact prop_canon (List.all_eq_true.mp hr s hs) x y
    · cases hit
  · rename_i r s
    split at hit
    · rename_i hr
      simp only [Bool.and_eq_true] at hr
      intro x y
      exact ⟨fun _ => prop_canon hr.2 y x, fun _ => prop_canon hr.1 x y⟩
    · cases hit
  · rename_i r
    split at hit
    · rename_i hr; intro x _ z _ _; exact prop_canon hr x z
    · cases hit
  · rename_i r
    split at hit
    · rename_i hr; intro x y _; exact prop_canon hr y x
    · cases hit
  · rename_i r
    split at hit
    · rename_i hr; intro x; exact prop_canon hr x x
    · cases hit
  · trivial
  · trivial
  · cases hit

/-! ## The route -/

/-- Rust's reachability test (`reverse_reach`/search). -/
def reachB (E : List (IRI × IRI)) (c t : IRI) : Bool :=
  decide (t = c) || decide (t ∈ reached E c)

theorem reachB_iff {E : List (IRI × IRI)} {c t : IRI} :
    reachB E c t = true ↔ FlatReach E c t := by
  rw [flatReach_iff]
  simp only [reachB, Bool.or_eq_true, decide_eq_true_eq, mem_reached_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · by_cases hct : t = c
      · exact Or.inl hct
      · exact Or.inr ⟨hct, h⟩

/-- The route: parse, decline on a disjoint pair with a common descendant
(checked at every node of the graph), publish `reached E c` as the row of `c`. -/
def flatDirect (O : Ontology) : Option (List (IRI × IRI) × (IRI → List IRI)) :=
  match parse O.axioms with
  | none => none
  | some (E, D) =>
      if D.all (fun p => (nodesOf E D).all fun c => !(reachB E c p.1 && reachB E c p.2)) then
        some (E, reached E)
      else none

theorem flatReach_off_nodes {E D : List (IRI × IRI)} {x t : IRI} (hx : x ∉ nodesOf E D)
    (h : FlatReach E x t) : t = x := by
  induction h with
  | refl => rfl
  | step _ he ih =>
      subst ih
      exact absurd (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, he, List.mem_cons_self⟩)) hx

/-- **Exactness of the flat direct route.** If the route answers, then for all
classes `a`, `b` the published reading `a = b ∨ b ∈ row a` is OWL 2
direct-semantics subsumption. -/
theorem flatDirect_exact {O : Ontology} {E : List (IRI × IRI)} {rows : IRI → List IRI}
    (h : flatDirect O = some (E, rows)) (a b : IRI) :
    (a = b ∨ b ∈ rows a) ↔ OWL.EntailsSub O a b := by
  unfold flatDirect at h
  split at h
  · cases h
  · rename_i E' D hparse
    split at h
    · rename_i hcheck
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinert : ∀ p ∈ D, ∀ x, ¬ (FlatReach E' x p.1 ∧ FlatReach E' x p.2) := by
        intro p hp x ⟨h1, h2⟩
        by_cases hx : x ∈ nodesOf E' D
        · have := List.all_eq_true.mp (List.all_eq_true.mp hcheck p hp) x hx
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at this
          rcases this with h | h
          · rw [← Bool.not_eq_true, reachB_iff] at h; exact h h1
          · rw [← Bool.not_eq_true, reachB_iff] at h; exact h h2
        · have := flatReach_off_nodes hx h1
          subst this
          exact hx (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩))
      have hread : (a = b ∨ b ∈ reached E' a) ↔ FlatReach E' a b := by
        rw [flatReach_iff, mem_reached_iff]
        constructor
        · rintro (rfl | ⟨_, h⟩)
          · exact Or.inl rfl
          · exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl rfl
          · by_cases hab : b = a
            · exact Or.inl hab.symm
            · exact Or.inr ⟨hab, h⟩
      rw [hread]
      constructor
      · intro hr DM Dom _ I hI x hx
        clear hread
        induction hr with
        | refl => exact hx
        | step _ he ih =>
            have hax := parse_complete hparse _ he
            have := hI _ hax x
            rw [ext_cls', ext_cls'] at this
            exact this ih
      · intro hent
        have := @hent DatatypeMap.trivial IRI ⟨""⟩ (canonInterp E') (canon_model hparse hinert) a
        exact this (FlatReach.refl a)
    · cases h

/-- **Consistency.** Whenever the route answers, the ontology is consistent
(the route prints `consistent: true` and no unsatisfiable class). -/
theorem flatDirect_consistent {O : Ontology} {E : List (IRI × IRI)} {rows : IRI → List IRI}
    (h : flatDirect O = some (E, rows)) : ¬ OWL.Inconsistent O ∧ ∀ a, ¬ OWL.Unsatisfiable O a := by
  unfold flatDirect at h
  split at h
  · cases h
  · rename_i E' D hparse
    split at h
    · rename_i hcheck
      have hinert : ∀ p ∈ D, ∀ x, ¬ (FlatReach E' x p.1 ∧ FlatReach E' x p.2) := by
        intro p hp x ⟨h1, h2⟩
        by_cases hx : x ∈ nodesOf E' D
        · have := List.all_eq_true.mp (List.all_eq_true.mp hcheck p hp) x hx
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at this
          rcases this with h | h
          · rw [← Bool.not_eq_true, reachB_iff] at h; exact h h1
          · rw [← Bool.not_eq_true, reachB_iff] at h; exact h h2
        · have := flatReach_off_nodes hx h1
          subst this
          exact hx (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩))
      have hm := canon_model hparse hinert
      refine ⟨fun hinc => @hinc DatatypeMap.trivial IRI ⟨""⟩ _ hm, fun a hu => ?_⟩
      exact @hu DatatypeMap.trivial IRI ⟨""⟩ _ hm a (FlatReach.refl a)
    · cases h

#print axioms mem_reached_iff
#print axioms canon_model
#print axioms flatDirect_exact
#print axioms flatDirect_consistent

end ContextCalculus.ELFlatDirect
