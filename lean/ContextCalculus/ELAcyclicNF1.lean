import ContextCalculus.ELFlatNF1

/-!
# The acyclic NF1 fast path of the ELC worker

`acyclic_nf1_taxonomy` in `engine/src/elcomplete.rs` answers without the
worklist when the normal forms are NF1 only (no role, no NF1 out of `TOP`, no
NF1 into `BOTTOM`) and the edge graph is acyclic. It drops self-loops and
edges into `TOP`, orders the concepts topologically (Kahn's algorithm,
declining when the order misses a concept, i.e. on a cycle), and computes the
strict successor closure in reverse order:
`closure[c] = ⋃ { {s} ∪ closure[s] | c → s }`.

This module models that computation. The topological order is produced by a
simple generator and then checked (`isTopo`); Rust's Kahn order passes the
same check, so the refinement obligation is only that Kahn's output is
topological. The main theorem `acyclicNF1_exact` states that whenever the fast
path answers, its rows are the exact semantic taxonomy.
-/

namespace ContextCalculus.ELAcyclicNF1

open ContextCalculus.ELCompletion

/-- Successors of `c` (Rust `outgoing[c]`). -/
def succs (E : List (Nat × Nat)) (c : Nat) : List Nat :=
  E.filterMap fun e => if e.1 = c then some e.2 else none

theorem mem_succs {E : List (Nat × Nat)} {c s : Nat} : s ∈ succs E c ↔ (c, s) ∈ E := by
  simp only [succs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, h, he⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  · intro h
    exact ⟨(c, s), h, by simp⟩

/-- Strict reachability (at least one edge). -/
inductive Plus (E : List (Nat × Nat)) : Nat → Nat → Prop where
  | base {x t : Nat} : (x, t) ∈ E → Plus E x t
  | step {x s t : Nat} : (x, s) ∈ E → Plus E s t → Plus E x t

theorem Plus.snoc {E : List (Nat × Nat)} {x m t : Nat} (h : Plus E x m) (he : (m, t) ∈ E) :
    Plus E x t := by
  induction h with
  | base h₁ => exact .step h₁ (.base he)
  | step h₁ _ ih => exact .step h₁ (ih he)

theorem flatReach_iff {E : List (Nat × Nat)} {x t : Nat} :
    FlatReach E x t ↔ x = t ∨ Plus E x t := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | step _ he ih =>
        rcases ih with rfl | hp
        · exact Or.inr (.base he)
        · exact Or.inr (hp.snoc he)
  · rintro (rfl | h)
    · exact .refl _
    · induction h with
      | base he => exact .step (.refl _) he
      | step he _ ih =>
          -- prepend an edge to a reach
          have : ∀ {y z : Nat}, FlatReach E y z → ∀ {w}, (w, y) ∈ E → FlatReach E w z := by
            intro y z hyz
            induction hyz with
            | refl => intro w hw; exact .step (.refl _) hw
            | step _ he' ih' => intro w hw; exact .step (ih' hw) he'
          exact this ih he

/-- Rust's closure step for one concept. -/
def closeStep (E : List (Nat × Nat)) (c : Nat) (cl : Nat → List Nat) : Nat → List Nat :=
  fun x => if x = c then (succs E c).flatMap (fun s => s :: cl s) else cl x

/-- Rust's reverse-order closure over a topological order. -/
def closure (E : List (Nat × Nat)) : List Nat → Nat → List Nat
  | [] => fun _ => []
  | c :: rest => closeStep E c (closure E rest)

/-- Every edge leaving the order lands later in the order. -/
def Topo (E : List (Nat × Nat)) (order : List Nat) : Prop :=
  order.Nodup ∧ ∀ e ∈ E, e.1 ∈ order → e.2 ∈ order ∧ order.idxOf e.1 < order.idxOf e.2

/-- Executable check of `Topo` with every concept of `V` in the order. -/
def isTopo (E : List (Nat × Nat)) (order : List Nat) : Bool :=
  decide order.Nodup && E.all fun e =>
    decide (e.1 ∈ order) && decide (e.2 ∈ order) && decide (order.idxOf e.1 < order.idxOf e.2)

theorem isTopo_spec {E : List (Nat × Nat)} {order : List Nat} (h : isTopo E order = true) :
    Topo E order := by
  simp only [isTopo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun e he _ => ⟨(h.2 e he).1.2, (h.2 e he).2⟩⟩

theorem Topo.tail {E : List (Nat × Nat)} {c : Nat} {rest : List Nat}
    (h : Topo E (c :: rest)) : Topo E rest := by
  obtain ⟨hnd, hE⟩ := h
  have hc : c ∉ rest := (List.nodup_cons.mp hnd).1
  refine ⟨(List.nodup_cons.mp hnd).2, fun e he h1 => ?_⟩
  have h1' : e.1 ∈ c :: rest := List.mem_cons_of_mem _ h1
  obtain ⟨h2, hlt⟩ := hE e he h1'
  have hne1 : e.1 ≠ c := fun h => hc (h ▸ h1)
  have hidx1 : (c :: rest).idxOf e.1 = rest.idxOf e.1 + 1 := by
    rw [List.idxOf_cons, beq_false_of_ne (Ne.symm hne1)]; rfl
  have hne2 : e.2 ≠ c := by
    intro h
    rw [h, List.idxOf_cons_self] at hlt
    omega
  have hidx2 : (c :: rest).idxOf e.2 = rest.idxOf e.2 + 1 := by
    rw [List.idxOf_cons, beq_false_of_ne (Ne.symm hne2)]; rfl
  refine ⟨?_, by omega⟩
  rcases List.mem_cons.mp h2 with h | h
  · exact absurd h hne2
  · exact h

theorem Topo.succ_mem_tail {E : List (Nat × Nat)} {c s : Nat} {rest : List Nat}
    (h : Topo E (c :: rest)) (he : (c, s) ∈ E) : s ∈ rest := by
  obtain ⟨hnd, hE⟩ := h
  obtain ⟨h2, hlt⟩ := hE (c, s) he List.mem_cons_self
  simp only [List.idxOf_cons_self] at hlt
  rcases List.mem_cons.mp h2 with h | h
  · have h' : s = c := h
    subst h'
    simp at hlt
  · exact h

/-- **The reverse-order closure is strict reachability.** -/
theorem mem_closure_iff {E : List (Nat × Nat)} :
    ∀ {order : List Nat}, Topo E order → ∀ {x : Nat}, x ∈ order →
      ∀ t, t ∈ closure E order x ↔ Plus E x t
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | c :: rest, htopo, x, hx, t => by
      have ih : ∀ {y}, y ∈ rest → ∀ t, t ∈ closure E rest y ↔ Plus E y t :=
        fun hy t => mem_closure_iff htopo.tail hy t
      have hc : c ∉ rest := (List.nodup_cons.mp htopo.1).1
      by_cases hxc : x = c
      · subst hxc
        simp only [closure, closeStep, if_true, List.mem_flatMap, List.mem_cons]
        constructor
        · rintro ⟨s, hs, rfl | ht⟩
          · exact .base (mem_succs.mp hs)
          · have hs' := mem_succs.mp hs
            exact .step hs' ((ih (htopo.succ_mem_tail hs') t).mp ht)
        · intro hp
          cases hp with
          | base he => exact ⟨t, mem_succs.mpr he, Or.inl rfl⟩
          | step he hst =>
              exact ⟨_, mem_succs.mpr he, Or.inr ((ih (htopo.succ_mem_tail he) t).mpr hst)⟩
      · have hx' : x ∈ rest := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h hxc
          · exact h
        simp only [closure, closeStep, if_neg hxc]
        exact ih hx' t

/-- Rust's edge filter: drop self-loops and edges into `top`. -/
def keptEdges (top : Nat) (E : List (Nat × Nat)) : List (Nat × Nat) :=
  E.filter fun e => decide (e.1 ≠ e.2) && decide (e.2 ≠ top)

/-- Dropping self-loops and edges into `top` keeps reachability to every
`t ≠ top` when no edge leaves `top`. -/
theorem flatReach_keptEdges_iff {top : Nat} {E : List (Nat × Nat)}
    (top_not_source : ∀ {t}, (top, t) ∉ E) {x t : Nat} (ht : t ≠ top) :
    FlatReach E x t ↔ FlatReach (keptEdges top E) x t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | @step middle target _ he ih =>
        by_cases hloop : middle = target
        · subst hloop
          exact ih ht
        · by_cases hmt : middle = top
          · subst hmt; exact absurd he top_not_source
          · have hkept : (middle, target) ∈ keptEdges top E := by
              simp [keptEdges, he, hloop, ht]
            have hm : middle ≠ top := hmt
            exact .step (ih hm) hkept
  · intro h
    clear ht
    induction h with
    | refl => exact .refl _
    | step _ he ih =>
        exact .step ih (List.mem_filter.mp he).1

/-- A simple topological-order generator (repeatedly emit the concepts with no
incoming kept edge from the remaining ones). It is unverified: its output is
checked by `isTopo`, and the fast path declines when the check fails. Rust
uses Kahn's algorithm. -/
def topoOrder (E : List (Nat × Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, remaining, acc => acc ++ remaining
  | fuel + 1, remaining, acc =>
      let ready := remaining.filter fun v =>
        !(E.any fun e => decide (e.2 = v) && decide (e.1 ∈ remaining))
      if ready.isEmpty then acc ++ remaining
      else topoOrder E fuel (remaining.filter fun v => !(ready.contains v)) (acc ++ ready)

/-- The fast path on normal forms `nf1 E`: `none` (decline) unless the
generated order is topological and contains every concept. -/
def acyclicNF1 (top : Nat) (V : List Nat) (E : List (Nat × Nat)) : Option (Nat → List Nat) :=
  let K := keptEdges top E
  let order := topoOrder K (V.length + 1) V []
  if isTopo K order && V.all (fun v => decide (v ∈ order)) then some (closure K order)
  else none

/-- **Exactness of the acyclic NF1 fast path.** Assume the normal forms are
the NF1 edges `E` only, `top ≠ bottom`, no edge leaves `top` and no edge enters
`bottom` (the Rust preconditions). If the fast path answers, then for every
concept `c ∈ V` other than `bottom` the published reading
`d = c ∨ d = top ∨ d ∈ row c` is exactly semantic subsumption, and the
ontology is consistent. -/
theorem acyclicNF1_exact {top bottom : Nat} {V : List Nat} {E : List (Nat × Nat)}
    {rows : Nat → List Nat} (h : acyclicNF1 top V E = some rows)
    (htb : top ≠ bottom) (top_not_source : ∀ {t}, (top, t) ∉ E)
    (not_into_bottom : ∀ {s}, (s, bottom) ∉ E)
    {c : Nat} (hc : c ∈ V) (hcb : c ≠ bottom) (d : Nat) :
    (d = c ∨ d = top ∨ d ∈ rows c) ↔
      EntailsSub (top := top) (bottom := bottom) (flatNF1Ontology (Role := Nat) E) c d := by
  unfold acyclicNF1 at h
  simp only at h
  split at h
  · rename_i hcheck
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨htopo, hall⟩ := hcheck
    have htopo' := isTopo_spec htopo
    have hcord := hall c hc
    -- semantic side: entailment is derivability of bottom or of `d`
    have hent : EntailsSub (top := top) (bottom := bottom) (flatNF1Ontology (Role := Nat) E) c d ↔
        Sub top bottom (flatNF1Ontology (Role := Nat) E) c bottom ∨
          Sub top bottom (flatNF1Ontology (Role := Nat) E) c d := by
      constructor
      · exact subsumption_complete c d
      · rintro (hb | hs) Domain I hI x hx
        · exact absurd (sub_sound hI hb x hx) (I.bottom_false x)
        · exact sub_sound hI hs x hx
    have hnobot : ¬ Sub top bottom (flatNF1Ontology (Role := Nat) E) c bottom := by
      intro hb
      rcases sub_to_top_or_flatReach top_not_source hb with hbt | hr
      · exact htb hbt.symm
      · cases hr with
        | refl => exact hcb rfl
        | step _ he => exact not_into_bottom he
    rw [hent]
    simp only [hnobot, false_or]
    constructor
    · rintro (rfl | rfl | hd)
      · exact Sub.refl _
      · exact Sub.top _
      · by_cases hdt : d = top
        · subst hdt; exact Sub.top _
        · apply flatReach_to_sub
          rw [flatReach_keptEdges_iff top_not_source hdt, flatReach_iff]
          exact Or.inr ((mem_closure_iff htopo' hcord d).mp hd)
    · intro hs
      rcases sub_to_top_or_flatReach top_not_source hs with hdt | hr
      · exact Or.inr (Or.inl hdt)
      · by_cases hdt : d = top
        · exact Or.inr (Or.inl hdt)
        · rw [flatReach_keptEdges_iff top_not_source hdt, flatReach_iff] at hr
          rcases hr with rfl | hp
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ((mem_closure_iff htopo' hcord d).mpr hp))
  · cases h

/-- The fast path's consistency verdict (`inconsistent: false`) is exact. -/
theorem acyclicNF1_consistent {top bottom : Nat} {E : List (Nat × Nat)}
    (htb : top ≠ bottom) (top_not_source : ∀ {t}, (top, t) ∉ E) :
    ¬ Unsatisfiable (top := top) (bottom := bottom) (flatNF1Ontology (Role := Nat) E) :=
  flatNF1_not_unsatisfiable htb top_not_source

#print axioms mem_closure_iff
#print axioms acyclicNF1_exact
#print axioms acyclicNF1_consistent

end ContextCalculus.ELAcyclicNF1
