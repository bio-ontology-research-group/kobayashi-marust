import ContextCalculus.SROIQ.ReflexiveRoleCollapse
import Mathlib.Computability.DFA
import Mathlib.Tactic.FinCases

/-! Exact two-state recognizers for the reflexive cyclic-square example.
Every positive head generates exactly the words of positive letters,
including the empty word. Inverse heads generate the inverse alphabet star.
This is an exact language theorem for the reflexive example, not a claim
about the nonreflexive raw-stack obstruction. -/
namespace ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example
open ContextCalculus.SRI (RoleT)
open AutomatonClosureObstacle (a b c d)

private theorem bc : SRIQ.RoleLe original b c := Proc.leB_iff.1 (by decide +kernel)
private theorem da : SRIQ.RoleLe original d a := Proc.leB_iff.1 (by decide +kernel)

private theorem empty_a : Gen original [] a :=
  gen_chain (by decide +kernel) genSeq_nil

private theorem square_a {u v : List (RoleT (Fin 4))}
    (hu : Gen original u a) (hv : Gen original v a) : Gen original (u ++ v) b := by
  simpa using gen_chain (O := original) (body := [a,a]) (T := b)
    (by decide +kernel) (genSeq_cons hu (genSeq_cons hv genSeq_nil))

private theorem square_c {u v : List (RoleT (Fin 4))}
    (hu : Gen original u c) (hv : Gen original v c) : Gen original (u ++ v) d := by
  simpa using gen_chain (O := original) (body := [c,c]) (T := d)
    (by decide +kernel) (genSeq_cons hu (genSeq_cons hv genSeq_nil))

private theorem a_to_b {w : List (RoleT (Fin 4))} (h : Gen original w a) : Gen original w b := by
  simpa using square_a h empty_a

private theorem a_to_c {w : List (RoleT (Fin 4))} (h : Gen original w a) : Gen original w c :=
  gen_mono (a_to_b h) bc

private theorem c_to_d {w : List (RoleT (Fin 4))} (h : Gen original w c) : Gen original w d := by
  simpa using square_c h (a_to_c empty_a)

private theorem c_to_a {w : List (RoleT (Fin 4))} (h : Gen original w c) : Gen original w a :=
  gen_mono (c_to_d h) da

private theorem b_to_a {w : List (RoleT (Fin 4))} (h : Gen original w b) : Gen original w a :=
  c_to_a (gen_mono h bc)

private theorem a_to_pos {w : List (RoleT (Fin 4))} (h : Gen original w a) (r : Fin 4) :
    Gen original w (.pos r) := by
  fin_cases r
  · exact h
  · exact a_to_b h
  · exact a_to_c h
  · exact c_to_d (a_to_c h)

private theorem pos_to_a {w : List (RoleT (Fin 4))} {r : Fin 4}
    (h : Gen original w (.pos r)) : Gen original w a := by
  fin_cases r
  · exact h
  · exact b_to_a h
  · exact c_to_a h
  · exact gen_mono h da

/-- Distinguishes the two alphabets; role names within one alphabet are unrestricted. -/
def forward : RoleT (Fin 4) → Bool
  | .pos _ => true
  | .inv _ => false

private theorem hierarchy_forward {R S : RoleT (Fin 4)} (h : SRIQ.RoleLe original R S) :
    forward R = forward S := by
  have hc : ∀ R S : RoleT (Fin 4), Proc.leB original R S = true → forward R = forward S := by
    decide +kernel
  exact hc R S (Proc.leB_iff.2 h)

private theorem rules_forward : ∀ entry ∈ rules original,
    ∀ R ∈ entry.2, forward R = forward entry.1 := by decide +kernel

private theorem flatten_forward (ws : List (List (RoleT (Fin 4))))
    (body : List (RoleT (Fin 4))) (target : Bool) (hl : ws.length = body.length)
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
      simp only [List.flatten_cons, List.mem_append] at hR
      rcases hR with hR | hR
      · exact (hw (w,B) (by simp) R hR).trans (hb B (by simp))
      · exact ih body (by simpa using hl)
          (fun S hS => hb S (by simp [hS]))
          (fun entry he => hw entry (List.mem_cons_of_mem _ he)) R hR

theorem gen_forward {w : List (RoleT (Fin 4))} {G : RoleT (Fin 4)} (h : Gen original w G) :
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

private theorem positive_generated {w : List (RoleT (Fin 4))}
    (h : ∀ R ∈ w, forward R = true) : Gen original w a := by
  induction w with
  | nil => exact empty_a
  | cons R w ih =>
    have hh := h R (by simp)
    have ht := ih (fun S hS => h S (by simp [hS]))
    cases R with
    | inv r => simp [forward] at hh
    | pos r =>
      exact b_to_a (square_a (pos_to_a (gen_self (.pos r))) ht)

/-- Exact language, including empty words and inverse heads. -/
theorem gen_iff_forward (w : List (RoleT (Fin 4))) (G : RoleT (Fin 4)) :
    Gen original w G ↔ ∀ R ∈ w, forward R = forward G := by
  constructor
  · exact gen_forward
  · intro h
    cases G with
    | pos r => exact a_to_pos (positive_generated h) r
    | inv r =>
      have hp : ∀ R ∈ flipW w, forward R = true := by
        intro R hR
        simp only [flipW, List.mem_reverse, List.mem_map] at hR
        obtain ⟨S,hS,rfl⟩ := hR
        have hh := h S hS
        cases S <;> simpa [forward, RoleT.flip] using hh
      have hg := gen_flip_of (a_to_pos (positive_generated hp) r)
      simpa using hg

/-- A two-state deterministic recognizer, with one rejecting sink. -/
def automaton (G : RoleT (Fin 4)) : DFA (RoleT (Fin 4)) Bool where
  step q R := q && (forward R == forward G)
  start := true
  accept := {true}

private theorem evalFrom_iff (G : RoleT (Fin 4)) (w : List (RoleT (Fin 4))) (q : Bool) :
    (automaton G).evalFrom q w = true ↔ q = true ∧ ∀ R ∈ w, forward R = forward G := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom]
  | cons R w ih =>
    rw [DFA.evalFrom_cons, ih]
    simp [automaton, Bool.and_eq_true, and_assoc]

theorem automaton_exact (G : RoleT (Fin 4)) (w : List (RoleT (Fin 4))) :
    w ∈ (automaton G).accepts ↔ Gen original w G := by
  rw [DFA.mem_accepts]
  change (automaton G).evalFrom true w = true ↔ _
  rw [evalFrom_iff, gen_iff_forward]
  simp

theorem language_regular (G : RoleT (Fin 4)) :
    Language.IsRegular {w : List (RoleT (Fin 4)) | Gen original w G} := by
  refine ⟨Bool, inferInstance, automaton G, ?_⟩
  ext w
  exact automaton_exact G w

end ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.gen_iff_forward
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.automaton_exact
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.language_regular
