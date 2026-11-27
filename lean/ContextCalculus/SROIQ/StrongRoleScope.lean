import ContextCalculus.SROIQ.StrongRoleCompiler
import Mathlib.Computability.DFA
import Mathlib.Tactic.FinCases

/-! A printed-W3C-admitted, genuinely regular hierarchy outside StrongRanking.
The finite recognizer and grammar equivalence are proved below; this is a scope
counterexample, not a change to any current compiler or admission predicate. -/
namespace ContextCalculus.SROIQ.StrongRoleScope
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Clause Ontology RoleLe)
open Proc (RT)
open RegularLanguageObstacle (a b c d p q)

def ontology : Ontology (Fin 1) (Fin 6) :=
  [.chain [p] a, .chain [q] b, .chain [b,c] p, .chain [a,d] q]

/-- Explicit witness matching the printed order bullets, not a guessed rank. -/
def printedLT (R S : RT 6) : Prop :=
  (R,S) ∈ [(b,p),(c,p),(a,q),(d,q),(b.flip,p),(c.flip,p),(a.flip,q),(d.flip,q)]

instance : DecidableRel printedLT := fun R S => by
  unfold printedLT
  infer_instance

theorem printed_order_witness : Proc.RegOrder ontology printedLT := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro R S hlt hle
    have hh : ∀ R S : RT 6, printedLT R S → Proc.leB ontology S R = false := by decide +kernel
    have hf := hh R S hlt
    rw [Proc.leB_iff.2 hle] at hf
    cases hf
  · intro body S hc hl
    simp only [ontology,List.mem_cons,List.not_mem_nil,or_false,Clause.chain.injEq] at hc
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp at hl
    · simp at hl
    · exact Or.inr (Or.inl (by decide +kernel))
    · exact Or.inr (Or.inl (by decide +kernel))

theorem printed_order_accepted : Proc.regularB ontology = true := by decide +kernel

theorem printed_order_exists : Proc.Regular ontology :=
  Proc.regularB_iff.1 printed_order_accepted

theorem compiler_declines : StrongRoleCompiler.admittedB ontology = false := by decide +kernel

theorem no_strong_ranking : ¬ ∃ rank, StrongRoleCompiler.StrongRanking ontology rank := by
  rintro ⟨rank,hr⟩
  have hh := StrongRoleCompiler.synthesis_of_strong hr
  rw [show Ranked.synthesisCheck (RoleEquivalenceNormalize.normalize ontology) = false from compiler_declines] at hh
  cases hh

def forward : RT 6 → Bool | .pos _ => true | .inv _ => false

private theorem hierarchy_forward {R S : RT 6} (h : RoleLe ontology R S) :
    forward R = forward S := by
  have hf : ∀ R S : RT 6, Proc.leB ontology R S = true → forward R = forward S := by decide +kernel
  exact hf R S (Proc.leB_iff.2 h)

private theorem rules_forward : ∀ entry ∈ rules ontology,
    ∀ R ∈ entry.2, forward R = forward entry.1 := by decide +kernel

private theorem flatten_forward (ws : List (List (RT 6))) (body : List (RT 6))
    (target : Bool) (hl : ws.length = body.length)
    (hb : ∀ R ∈ body, forward R = target)
    (hw : ∀ entry ∈ ws.zip body, ∀ R ∈ entry.1, forward R = forward entry.2) :
    ∀ R ∈ ws.flatten, forward R = target := by
  induction ws generalizing body with
  | nil => simp
  | cons w ws ih =>
    cases body with
    | nil => simp at hl
    | cons B body =>
      intro R hR
      simp only [List.flatten_cons,List.mem_append] at hR
      rcases hR with hR | hR
      · exact (hw (w,B) (by simp) R hR).trans (hb B (by simp))
      · exact ih body (by simpa using hl) (fun S hS => hb S (by simp [hS]))
          (fun entry he => hw entry (List.mem_cons_of_mem _ he)) R hR

theorem gen_forward {w : List (RT 6)} {G : RT 6} (h : Gen ontology w G) :
    ∀ R ∈ w, forward R = forward G := by
  induction h with
  | letter hle =>
    intro R hR
    simp only [List.mem_singleton] at hR
    subst R
    exact hierarchy_forward hle
  | rule ws hr hle hlen hc ih =>
    exact flatten_forward ws _ _ hlen
      (fun R hR => (rules_forward _ hr R hR).trans (hierarchy_forward hle)) ih

/-- Start=0, expecting C=1, accepting=2, rejecting sink=3. -/
def step (x : Fin 4) (R : RT 6) : Fin 4 :=
  if x = 0 then if R = a ∨ R = p then 2 else if R = b ∨ R = q then 1 else 3
  else if x = 1 then if R = c then 2 else 3
  else if x = 2 then if R = d then 1 else 3
  else 3

def automaton : DFA (RT 6) (Fin 4) where
  step := step
  start := 0
  accept := {2}

/-- A finite relational model supplies the soundness direction. The table is
checked against every ontology clause, not trusted as a computed closure. -/
def edges (r : Fin 6) : List (Fin 4 × Fin 4) :=
  if r = 0 then [(0, 2), (1, 3), (2, 3), (3, 3)] else
  if r = 1 then [(0, 1), (1, 3), (2, 3), (3, 3)] else
  if r = 2 then [(0, 3), (1, 2), (2, 3), (3, 3)] else
  if r = 3 then [(0, 3), (1, 3), (2, 1), (3, 3)] else
  if r = 4 then [(0, 2), (1, 3), (2, 3), (3, 3)] else
  if r = 5 then [(0, 1), (1, 3), (2, 3), (3, 3)] else
  []

def model : Interp (Fin 4) (Fin 1) (Fin 6) where
  c _ _ := False
  r R x y := (x,y) ∈ edges R

private theorem model_ok : SRIQ.models model ontology := by
  simp only [SRIQ.models,ontology,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  simp only [SRIQ.satClause,Interp.path,Interp.rt,model,a,b,c,d,p,q]
  refine ⟨?_,?_,?_,?_⟩
  · rintro x y ⟨z,h,rfl⟩
    exact h
  · rintro x y ⟨z,h,rfl⟩
    exact h
  · rintro x y ⟨z,hxz,t,hzt,rfl⟩
    have hc : ∀ x z t : Fin 4, (x,z) ∈ edges 1 → (z,t) ∈ edges 2 → (x,t) ∈ edges 4 := by decide +kernel
    exact hc x z t hxz hzt
  · rintro x y ⟨z,hxz,t,hzt,rfl⟩
    have hc : ∀ x z t : Fin 4, (x,z) ∈ edges 0 → (z,t) ∈ edges 3 → (x,t) ∈ edges 5 := by decide +kernel
    exact hc x z t hxz hzt

private theorem step_edge : ∀ (R : Fin 6) (x : Fin 4), model.rt (.pos R) x (step x (.pos R)) := by
  change ∀ R x, (x,step x (.pos R)) ∈ edges R
  decide +kernel

private theorem model_a : ∀ x, model.rt a 0 x → x = 2 := by
  change ∀ x, (0,x) ∈ edges 0 → x = 2
  decide +kernel

private theorem run_path (w : List (RT 6)) (hw : ∀ R ∈ w, forward R = true) (x : Fin 4) :
    model.path w x (automaton.evalFrom x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons R w ih =>
    have hh := hw R (by simp)
    have ht := ih (fun S hS => hw S (by simp [hS])) (step x R)
    cases R with
    | inv r => simp [forward] at hh
    | pos r => exact ⟨_,step_edge r x,ht⟩

theorem gen_accepted {w : List (RT 6)} (h : Gen ontology w a) : w ∈ automaton.accepts := by
  rw [DFA.mem_accepts]
  exact model_a _ (gen_sound model_ok h 0 _ (run_path w (gen_forward h) 0))

private theorem pa : RoleLe ontology p a := Proc.leB_iff.1 (by decide +kernel)
private theorem qb : RoleLe ontology q b := Proc.leB_iff.1 (by decide +kernel)

private theorem append_c {w : List (RT 6)} (h : Gen ontology w b) :
    Gen ontology (w ++ [c]) a :=
  gen_mono (gen_chain (by decide +kernel) (genSeq_cons h (genSeq_cons (gen_self c) genSeq_nil))) pa

private theorem append_d {w : List (RT 6)} (h : Gen ontology w a) :
    Gen ontology (w ++ [d]) b :=
  gen_mono (gen_chain (by decide +kernel) (genSeq_cons h (genSeq_cons (gen_self d) genSeq_nil))) qb

/-- Semantic invariant of each live recognizer state. -/
def Invariant (w : List (RT 6)) (x : Fin 4) : Prop :=
  if x = 0 then w = [] else if x = 1 then Gen ontology w b
  else if x = 2 then Gen ontology w a else True

private theorem invariant_step (w : List (RT 6)) (x : Fin 4) (R : RT 6)
    (h : Invariant w x) : Invariant (w ++ [R]) (step x R) := by
  fin_cases x
  · have hw : w = [] := h
    subst w
    by_cases ha : R = a ∨ R = p
    · simp only [step,if_pos ha]
      change Gen ontology [R] a
      rcases ha with rfl | rfl
      · exact gen_self _
      · exact Gen.letter pa
    · by_cases hb : R = b ∨ R = q
      · simp only [step,if_neg ha,if_pos hb]
        change Gen ontology [R] b
        rcases hb with rfl | rfl
        · exact gen_self _
        · exact Gen.letter qb
      · simp [step,ha,hb,Invariant]
  · have hw : Gen ontology w b := h
    by_cases hc : R = c
    · subst R
      simpa [step,Invariant] using append_c hw
    · simp [step,hc,Invariant]
  · have hw : Gen ontology w a := h
    by_cases hd : R = d
    · subst R
      simpa [step,Invariant] using append_d hw
    · simp [step,hd,Invariant]
  · simp [step,Invariant]

theorem eval_invariant (w : List (RT 6)) : Invariant w (automaton.eval w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w R ih =>
    rw [DFA.eval_append_singleton]
    exact invariant_step w _ R ih

theorem automaton_exact (w : List (RT 6)) : w ∈ automaton.accepts ↔ Gen ontology w a := by
  constructor
  · intro h
    have he : automaton.eval w = 2 := h
    have hi := eval_invariant w
    rw [he] at hi
    exact hi
  · exact gen_accepted

theorem language_regular : Language.IsRegular {w : List (RT 6) | Gen ontology w a} := by
  refine ⟨Fin 4,inferInstance,automaton,?_⟩
  ext w
  exact automaton_exact w

/-- A regular-language example omitted by strong ranking, despite the printed
OWL order condition. This does not quantify over all legal source syntax. -/
theorem regular_language_omitted : Proc.Regular ontology ∧
    Language.IsRegular {w : List (RT 6) | Gen ontology w a} ∧
    StrongRoleCompiler.admittedB ontology = false :=
  ⟨printed_order_exists,language_regular,compiler_declines⟩

/-- Semantically harmless transitivity through an alias is outside the literal
printed recursion-equality alternatives, but admitted after normalization. -/
def aliasOntology : Ontology (Fin 1) (Fin 2) :=
  [.chain [.pos 0] (.pos 1), .chain [.pos 1] (.pos 0),
   .chain [.pos 0,.pos 0] (.pos 1)]

theorem alias_printed_order_declines : Proc.regularB aliasOntology = false := by decide +kernel

theorem alias_compiler_accepts : StrongRoleCompiler.admittedB aliasOntology = true := by decide +kernel

theorem alias_languages_regular (R : RT 2) :
    Language.IsRegular {w : List (RT 2) | Gen aliasOntology w R} :=
  StrongRoleCompiler.admitted_languages_regular alias_compiler_accepts R

/-- The executable boundaries are incomparable; the new guard is not an
implementation of the printed W3C conformance predicate. -/
theorem boundaries_incomparable :
    (Proc.regularB ontology = true ∧ StrongRoleCompiler.admittedB ontology = false) ∧
    (Proc.regularB aliasOntology = false ∧ StrongRoleCompiler.admittedB aliasOntology = true) :=
  ⟨⟨printed_order_accepted,compiler_declines⟩,⟨alias_printed_order_declines,alias_compiler_accepts⟩⟩

end ContextCalculus.SROIQ.StrongRoleScope
#print axioms ContextCalculus.SROIQ.StrongRoleScope.printed_order_exists
#print axioms ContextCalculus.SROIQ.StrongRoleScope.compiler_declines
#print axioms ContextCalculus.SROIQ.StrongRoleScope.no_strong_ranking
#print axioms ContextCalculus.SROIQ.StrongRoleScope.gen_accepted

#print axioms ContextCalculus.SROIQ.StrongRoleScope.automaton_exact
#print axioms ContextCalculus.SROIQ.StrongRoleScope.language_regular
#print axioms ContextCalculus.SROIQ.StrongRoleScope.regular_language_omitted

#print axioms ContextCalculus.SROIQ.StrongRoleScope.alias_printed_order_declines
#print axioms ContextCalculus.SROIQ.StrongRoleScope.alias_compiler_accepts
#print axioms ContextCalculus.SROIQ.StrongRoleScope.alias_languages_regular
#print axioms ContextCalculus.SROIQ.StrongRoleScope.boundaries_incomparable

#print axioms ContextCalculus.SROIQ.StrongRoleScope.printed_order_witness
