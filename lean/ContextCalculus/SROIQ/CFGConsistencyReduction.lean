import ContextCalculus.SROIQ.CFGRoleEncoding

/-! A finite effective reduction from disjointness of two start languages of
one finite CFG to consistency under the current printed-order predicate.
This file proves the reduction, not an internal computability theorem. -/
namespace ContextCalculus.SROIQ.CFG
open SRI (Interp)
open SRIQ (Clause Ontology)
variable {t k : Nat}

def constraints (a b : Fin k) : Ontology (Fin 4) (Fin (roleCount t k)) :=
  [.gci [] [0], .exRight 0 (role .seed) 1,
   .allRight 1 (role (.low a false)) 2,
   .allRight 1 (role (.low b false)) 3, .gci [2,3] []] ++
  (List.finRange t).map (fun x => .exRight 0 (role (.terminal x)) 0)

def reduction (rs : List (Rule t k)) (a b : Fin k) : Ontology (Fin 4) (Fin (roleCount t k)) :=
  roleOntology rs ++ constraints a b

def Satisfiable {n m : Nat} (O : Ontology (Fin n) (Fin m)) : Prop :=
  ∃ (D : Type), Nonempty D ∧ ∃ I : Interp D (Fin n) (Fin m), SRIQ.models I O

def LanguagesDisjoint (rs : List (Rule t k)) (a b : Fin k) : Prop :=
  ∀ w, ¬ (w ∈ (grammar rs a).language ∧ w ∈ (grammar rs b).language)

theorem reduction_regular (rs : List (Rule t k)) (a b : Fin k) :
    Proc.regularB (reduction rs a b) = true := by
  apply shaped_regularB
  intro body R hc
  rcases List.mem_append.1 hc with hc | hc
  · exact roleOntology_shaped rs body R hc
  · simp only [constraints,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at hc
    rcases hc with hc | ⟨x,_,hx⟩
    · rcases hc with h | h | h | h | h <;> cases h
    · cases hx

private theorem model_parts {D : Type} {rs : List (Rule t k)} {a b : Fin k}
    {I : Interp D (Fin 4) (Fin (roleCount t k))} (hI : SRIQ.models I (reduction rs a b)) :
    SRIQ.models I (roleOntology rs) ∧ SRIQ.models I (constraints a b) := by
  exact ⟨fun cl hc => hI cl (List.mem_append_left _ hc),
    fun cl hc => hI cl (List.mem_append_right _ hc)⟩

private theorem constraints_core {D : Type} {a b : Fin k}
    {I : Interp D (Fin 4) (Fin (roleCount t k))} (hI : SRIQ.models I (constraints a b)) :
    (∀ x, I.c 0 x) ∧
    (∀ x, I.c 0 x → ∃ y, I.rt (role .seed) x y ∧ I.c 1 y) ∧
    (∀ x, I.c 1 x → ∀ y, I.rt (role (.low a false)) x y → I.c 2 y) ∧
    (∀ x, I.c 1 x → ∀ y, I.rt (role (.low b false)) x y → I.c 3 y) ∧
    (∀ x, ¬ (I.c 2 x ∧ I.c 3 x)) := by
  have h0 := hI (.gci [] [0]) (by simp [constraints])
  have h1 := hI (.exRight 0 (role .seed) 1) (by simp [constraints])
  have h2 := hI (.allRight 1 (role (.low a false)) 2) (by simp [constraints])
  have h3 := hI (.allRight 1 (role (.low b false)) 3) (by simp [constraints])
  have h4 := hI (.gci [2,3] []) (by simp [constraints])
  refine ⟨?_,h1,h2,h3,?_⟩
  · simpa [SRIQ.satClause] using h0
  · simpa [SRIQ.satClause] using h4

private theorem terminal_paths {D : Type} {a b : Fin k}
    {I : Interp D (Fin 4) (Fin (roleCount t k))} (hI : SRIQ.models I (constraints a b))
    (w : List (Fin t)) (x : D) : ∃ y, paths (symbolRelation I) (w.map Symbol.terminal) x y := by
  have ht := (constraints_core hI).1
  induction w generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons a w ih =>
    have he := hI (.exRight 0 (role (.terminal a)) 0)
      (by simp [constraints]) x (ht x)
    obtain ⟨z,hxz,_⟩ := he
    obtain ⟨y,hzy⟩ := ih z
    exact ⟨y,z,hxz,hzy⟩

theorem satisfiable_disjoint {rs : List (Rule t k)} {a b : Fin k}
    (h : Satisfiable (reduction rs a b)) : LanguagesDisjoint rs a b := by
  obtain ⟨D,⟨x⟩,I,hI⟩ := h
  obtain ⟨hg,hc⟩ := model_parts hI
  obtain ⟨ht,he,ha,hb,hbad⟩ := constraints_core hc
  obtain ⟨root,_,hr⟩ := he x (ht x)
  intro w ⟨hwa,hwb⟩
  obtain ⟨y,hp⟩ := terminal_paths hc w root
  have hA := generated_sound (grammar rs a) (symbolRelation I)
    (encoded_grammar_model rs a I hg) hwa hp
  have hB := generated_sound (grammar rs b) (symbolRelation I)
    (encoded_grammar_model rs b I hg) hwb hp
  exact hbad y ⟨ha root hr y (hA false),hb root hr y (hB false)⟩

def rootConcepts (rs : List (Rule t k)) (a b : Fin k) (C : Fin 4) (w : List (Fin t)) : Prop :=
  if C = 0 then True else if C = 1 then w = []
  else if C = 2 then w ∈ (grammar rs a).language else w ∈ (grammar rs b).language

private theorem word_constraints {rs : List (Rule t k)} {a b : Fin k}
    (hd : LanguagesDisjoint rs a b) :
    SRIQ.models (wordInterp rs a (rootConcepts rs a b)) (constraints a b) := by
  let I := wordInterp rs a (rootConcepts rs a b)
  intro cl hc
  simp only [constraints,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl) | ⟨x,_,rfl⟩
  · intro x _
    exact ⟨0,by simp,by simp [wordInterp,rootConcepts]⟩
  · intro x _
    exact ⟨[],(wordInterp_rt rs a _ .seed x []).2 rfl,by simp [wordInterp,rootConcepts]⟩
  · intro x hx y hy
    have hx' : x = [] := by simpa [wordInterp,rootConcepts] using hx
    subst x
    obtain ⟨w,hw,hy⟩ := (wordInterp_rt rs a _ (.low a false) [] y).1 hy
    simp only [List.nil_append] at hy
    subst y
    exact hw
  · intro x hx y hy
    have hx' : x = [] := by simpa [wordInterp,rootConcepts] using hx
    subst x
    obtain ⟨w,hw,hy⟩ := (wordInterp_rt rs a _ (.low b false) [] y).1 hy
    simp only [List.nil_append] at hy
    subst y
    exact hw
  · intro x hx
    exact False.elim (hd x ⟨hx 2 (by simp),hx 3 (by simp)⟩)
  · intro w _
    exact ⟨w ++ [x],(wordInterp_rt rs a _ (.terminal x) w _).2 rfl,
      by simp [wordInterp,rootConcepts]⟩

theorem disjoint_satisfiable {rs : List (Rule t k)} {a b : Fin k}
    (hd : LanguagesDisjoint rs a b) : Satisfiable (reduction rs a b) := by
  refine ⟨List (Fin t),⟨[]⟩,wordInterp rs a (rootConcepts rs a b),?_⟩
  intro cl hc
  rcases List.mem_append.1 hc with hc | hc
  · exact wordInterp_models rs a _ cl hc
  · exact word_constraints hd cl hc

/-- Exact unbounded semantic reduction. There is no finite-model, bounded-word,
bounded-derivation or supplied-automaton premise. -/
theorem consistency_iff_disjoint (rs : List (Rule t k)) (a b : Fin k) :
    Satisfiable (reduction rs a b) ↔ LanguagesDisjoint rs a b :=
  ⟨satisfiable_disjoint,disjoint_satisfiable⟩

end ContextCalculus.SROIQ.CFG
#print axioms ContextCalculus.SROIQ.CFG.reduction_regular
#print axioms ContextCalculus.SROIQ.CFG.consistency_iff_disjoint
