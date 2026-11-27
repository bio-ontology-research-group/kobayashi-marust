import Mathlib.Data.Finset.Dedup
import ContextCalculus.SROIQ.CFGRoleOrder
import ContextCalculus.SROIQ.CFGRelationalSemantics

/-! Effective colored grammar encoding; both semantic directions are over the
original unbounded CFG derivations, including epsilon and unit productions. -/
namespace ContextCalculus.SROIQ.CFG
open SRI (RoleT Interp)
open SRIQ (Clause Ontology)
open Proc (RT)
variable {t k n : Nat}
abbrev Rule (t k : Nat) := ContextFreeRule (Fin t) (Fin k)

def grammar (rs : List (Rule t k)) (initial : Fin k) : ContextFreeGrammar (Fin t) where
  NT := Fin k
  initial := initial
  rules := rs.toFinset

def symbolRole (c : Bool) : Symbol (Fin t) (Fin k) → RT (roleCount t k)
  | .terminal a => role (.terminal a)
  | .nonterminal A => role (.low A (!c))

def production (r : Rule t k) (c : Bool) : Clause (Fin n) (Fin (roleCount t k)) :=
  .chain (r.output.map (symbolRole c) ++ [role .pad]) (role (.high r.input c))

def roleOntology (rs : List (Rule t k)) : Ontology (Fin n) (Fin (roleCount t k)) :=
  .chain [] (role .pad) ::
  (((copies k).map fun (A,c) => .chain [role (.high A c)] (role (.low A c))) ++
  (rs.flatMap fun r => [production r false,production r true]))

theorem mem_pad (rs : List (Rule t k)) :
    Clause.chain [] (role .pad) ∈ roleOntology (n := n) rs := by simp [roleOntology]

theorem mem_copy (rs : List (Rule t k)) (A : Fin k) (c : Bool) :
    Clause.chain [role (.high A c)] (role (.low A c)) ∈ roleOntology (n := n) rs := by
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  exact List.mem_map.2 ⟨(A,c),mem_copies A c,rfl⟩

theorem mem_production {rs : List (Rule t k)} {r : Rule t k} (hr : r ∈ rs) (c : Bool) :
    production (n := n) r c ∈ roleOntology rs := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_flatMap.2
  exact ⟨r,hr,by cases c <;> simp⟩

theorem production_shaped (r : Rule t k) (c : Bool) :
    ChainShape (r.output.map (symbolRole c) ++ [role .pad]) (role (.high r.input c)) := by
  refine Or.inr ⟨r.input,c,Or.inr ⟨rfl,?_⟩⟩
  by_cases he : r.output = []
  · exact Or.inl (by simp [he])
  · apply Or.inr
    refine ⟨by simp only [List.length_append,List.length_map,List.length_singleton];
               have := List.length_pos_iff.2 he; omega,?_⟩
    intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hR
      cases s with
      | terminal a => exact ⟨.terminal a,rfl,True.intro⟩
      | nonterminal A => exact ⟨.low A (!c),rfl,rfl⟩
    · simp only [List.mem_singleton] at hR
      exact ⟨.pad,hR,True.intro⟩

theorem roleOntology_shaped (rs : List (Rule t k)) : Shaped (roleOntology (n := n) rs) := by
  intro body R h
  simp only [roleOntology,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap] at h
  rcases h with he | ⟨p,_,he⟩ | ⟨r,_,hr⟩
  · obtain ⟨rfl,rfl⟩ := Clause.chain.inj he
    exact Or.inl ⟨rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Clause.chain.inj he
    exact Or.inr ⟨p.1,p.2,Or.inl ⟨rfl,rfl⟩⟩
  · simp only [List.not_mem_nil,or_false] at hr
    rcases hr with he | he
    all_goals
      obtain ⟨rfl,rfl⟩ := Clause.chain.inj he
      exact production_shaped _ _

theorem roleOntology_regular (rs : List (Rule t k)) :
    Proc.regularB (roleOntology (n := n) rs) = true := shaped_regularB (roleOntology_shaped rs)

variable {D : Type}

def symbolRelation (I : Interp D (Fin n) (Fin (roleCount t k))) :
    Symbol (Fin t) (Fin k) → D → D → Prop
  | .terminal a,x,y => I.rt (role (.terminal a)) x y
  | .nonterminal A,x,y => ∀ c, I.rt (role (.low A c)) x y

theorem symbol_paths (I : Interp D (Fin n) (Fin (roleCount t k))) (c : Bool)
    (u : List (Symbol (Fin t) (Fin k))) {x y : D}
    (h : paths (symbolRelation I) u x y) : I.path (u.map (symbolRole c)) x y := by
  induction u generalizing x with
  | nil => exact h
  | cons a u ih =>
    obtain ⟨z,hxz,hzy⟩ := h
    refine ⟨z,?_,ih hzy⟩
    cases a with
    | terminal a => exact hxz
    | nonterminal A => exact hxz (!c)

theorem encoded_grammar_model (rs : List (Rule t k)) (initial : Fin k)
    (I : Interp D (Fin n) (Fin (roleCount t k))) (hI : SRIQ.models I (roleOntology rs)) :
    GrammarModel (grammar rs initial) (symbolRelation I) := by
  intro r hr x y hp c
  have pad : I.rt (role .pad) y y := hI _ (mem_pad rs) y y rfl
  have body := symbol_paths I c r.output hp
  have hg : I.rt (role (.high r.input c)) x y :=
    hI _ (mem_production (List.mem_toFinset.1 hr) c) x y ((path_append I _ _ _ _).2
      ⟨y,body,⟨y,pad,rfl⟩⟩)
  exact hI _ (mem_copy rs r.input c) x y ⟨y,hg,rfl⟩

def atomWordRelation (rs : List (Rule t k)) (initial : Fin k) :
    Atom t k → List (Fin t) → List (Fin t) → Prop
  | .terminal a,x,y => y = x ++ [a]
  | .pad,x,y => x = y
  | .seed,_,y => y = []
  | .low A _,x,y => ∃ w, generates (grammar rs initial) A w ∧ y = x ++ w
  | .high A _,x,y => ∃ w, generates (grammar rs initial) A w ∧ y = x ++ w

def wordInterp (rs : List (Rule t k)) (initial : Fin k)
    (concept : Fin n → List (Fin t) → Prop) : Interp (List (Fin t)) (Fin n) (Fin (roleCount t k)) where
  c := concept
  r R x y := ∃ a, code a = R ∧ atomWordRelation rs initial a x y

@[simp] theorem wordInterp_rt (rs : List (Rule t k)) (initial : Fin k)
    (concept : Fin n → List (Fin t) → Prop) (a : Atom t k) (x y : List (Fin t)) :
    (wordInterp rs initial concept).rt (role a) x y ↔ atomWordRelation rs initial a x y := by
  change (∃ b,code b = code a ∧ _) ↔ _
  simp only [code_injective.eq_iff,exists_eq_left]

theorem wordInterp_symbols (rs : List (Rule t k)) (initial : Fin k)
    (concept : Fin n → List (Fin t) → Prop) (c : Bool)
    (u : List (Symbol (Fin t) (Fin k))) (x y : List (Fin t)) :
    (wordInterp rs initial concept).path (u.map (symbolRole c)) x y ↔
      paths (wordRelation (grammar rs initial)) u x y := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [List.map_cons,Interp.path,paths,ih]
    cases a <;> simp only [symbolRole,wordInterp_rt,atomWordRelation,wordRelation]

theorem wordInterp_models (rs : List (Rule t k)) (initial : Fin k)
    (concept : Fin n → List (Fin t) → Prop) :
    SRIQ.models (wordInterp rs initial concept) (roleOntology rs) := by
  let I := wordInterp rs initial concept
  intro cl hcl
  simp only [roleOntology,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap] at hcl
  rcases hcl with rfl | ⟨⟨A,c⟩,_,rfl⟩ | ⟨r,hr,hcl⟩
  · intro x y hxy
    exact (wordInterp_rt rs initial concept .pad x y).2 hxy
  · intro x y hp
    have he := (path_single I _ _ _).1 hp
    simpa only [I,wordInterp_rt,atomWordRelation] using he
  · have hp : ∀ c, SRIQ.satClause I (production r c) := by
      intro c x y hp
      obtain ⟨z,hxz,hzy⟩ := (path_append I _ _ _ _).1 hp
      have hzy' : z = y := (wordInterp_rt rs initial concept .pad z y).1
        ((path_single I _ _ _).1 hzy)
      subst y
      apply (wordInterp_rt rs initial concept (.high r.input c) x z).2
      have hr' : r ∈ (grammar rs initial).rules := by
        change r ∈ rs.toFinset
        exact List.mem_toFinset.2 hr
      exact word_model (grammar rs initial) r hr' x z
        ((wordInterp_symbols rs initial concept c r.output x z).1 hxz)
    simp only [List.not_mem_nil,or_false] at hcl
    rcases hcl with rfl | rfl <;> exact hp _

end ContextCalculus.SROIQ.CFG
#print axioms ContextCalculus.SROIQ.CFG.roleOntology_regular
#print axioms ContextCalculus.SROIQ.CFG.encoded_grammar_model
#print axioms ContextCalculus.SROIQ.CFG.wordInterp_models
