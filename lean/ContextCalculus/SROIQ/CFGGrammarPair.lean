import ContextCalculus.SROIQ.CFGConsistencyReduction

/-! Two independently supplied finite grammars embed effectively into the
single-rule-list, two-start format of the ontology reduction. -/
namespace ContextCalculus.SROIQ.CFG
variable {T N M : Type}

def mapSymbol (f : N → M) : Symbol T N → Symbol T M
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (f A)

def mapRule (f : N → M) (r : ContextFreeRule T N) : ContextFreeRule T M :=
  ⟨f r.input,r.output.map (mapSymbol f)⟩

theorem map_rewriting (f : N → M) (r : ContextFreeRule T N)
    {u v : List (Symbol T N)} (h : r.Rewrites u v) :
    (mapRule f r).Rewrites (u.map (mapSymbol f)) (v.map (mapSymbol f)) := by
  induction h with
  | head s => simpa [mapRule,mapSymbol] using
      ContextFreeRule.Rewrites.head (r := mapRule f r) (s.map (mapSymbol f))
  | cons a h ih => exact .cons _ ih

theorem map_derivation (g : ContextFreeGrammar T) (h : ContextFreeGrammar T)
    (f : g.NT → h.NT) (hr : ∀ r ∈ g.rules, mapRule f r ∈ h.rules)
    {u v : List (Symbol T g.NT)} (hd : g.Derives u v) :
    h.Derives (u.map (mapSymbol f)) (v.map (mapSymbol f)) := by
  induction hd with
  | refl => exact .refl _
  | tail hd hs ih =>
    obtain ⟨r,hmem,hw⟩ := hs
    exact ih.trans_produces ⟨mapRule f r,hr r hmem,map_rewriting f r hw⟩

variable {t k l : Nat}

def pairRules (rs : List (Rule t k)) (ss : List (Rule t l)) : List (Rule t (k+l)) :=
  rs.map (mapRule (Fin.castAdd l)) ++ ss.map (mapRule (Fin.natAdd k))

def pairRelation (rs : List (Rule t k)) (ss : List (Rule t l)) (a : Fin k) (b : Fin l) :
    Symbol (Fin t) (Fin (k+l)) → List (Fin t) → List (Fin t) → Prop
  | .terminal x => fun u v => v = u ++ [x]
  | .nonterminal A => Fin.addCases
      (fun x => wordRelation (grammar rs a) (.nonterminal x))
      (fun x => wordRelation (grammar ss b) (.nonterminal x)) A

private theorem pair_left_paths (rs : List (Rule t k)) (ss : List (Rule t l))
    (a : Fin k) (b : Fin l) (u : List (Symbol (Fin t) (Fin k))) (x y : List (Fin t)) :
    paths (pairRelation rs ss a b) (u.map (mapSymbol (Fin.castAdd l))) x y ↔
      paths (wordRelation (grammar rs a)) u x y := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih =>
    simp only [List.map_cons,paths,ih]
    cases s <;> simp only [mapSymbol,pairRelation,Fin.addCases_left,wordRelation]

private theorem pair_right_paths (rs : List (Rule t k)) (ss : List (Rule t l))
    (a : Fin k) (b : Fin l) (u : List (Symbol (Fin t) (Fin l))) (x y : List (Fin t)) :
    paths (pairRelation rs ss a b) (u.map (mapSymbol (Fin.natAdd k))) x y ↔
      paths (wordRelation (grammar ss b)) u x y := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih =>
    simp only [List.map_cons,paths,ih]
    cases s <;> simp only [mapSymbol,pairRelation,Fin.addCases_right,wordRelation]

theorem pair_model (rs : List (Rule t k)) (ss : List (Rule t l))
    (a : Fin k) (b : Fin l) (initial : Fin (k+l)) :
    GrammarModel (grammar (pairRules rs ss) initial) (pairRelation rs ss a b) := by
  intro r hr x y hp
  change Rule t (k+l) at r
  have hr' : r ∈ pairRules rs ss := by
    change r ∈ (pairRules rs ss).toFinset at hr
    exact List.mem_toFinset.1 hr
  rcases List.mem_append.1 hr' with hr' | hr'
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hr'
    have hs' : s ∈ (grammar rs a).rules := by
      change s ∈ rs.toFinset
      exact List.mem_toFinset.2 hs
    simpa only [mapRule,pairRelation,Fin.addCases_left] using
      word_model (grammar rs a) s hs' x y ((pair_left_paths rs ss a b s.output x y).1 hp)
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hr'
    have hs' : s ∈ (grammar ss b).rules := by
      change s ∈ ss.toFinset
      exact List.mem_toFinset.2 hs
    simpa only [mapRule,pairRelation,Fin.addCases_right] using
      word_model (grammar ss b) s hs' x y ((pair_right_paths rs ss a b s.output x y).1 hp)

private theorem terminal_word_path (rs : List (Rule t k)) (ss : List (Rule t l))
    (a : Fin k) (b : Fin l) (w x : List (Fin t)) :
    paths (pairRelation rs ss a b) (w.map Symbol.terminal) x (x ++ w) := by
  induction w generalizing x with
  | nil => simp [paths]
  | cons c w ih =>
    exact ⟨x ++ [c],rfl,by simpa only [List.append_assoc,List.singleton_append] using ih (x ++ [c])⟩

theorem pair_left_language (rs : List (Rule t k)) (ss : List (Rule t l))
    (a : Fin k) (b : Fin l) (w : List (Fin t)) :
    w ∈ (grammar (pairRules rs ss) (Fin.castAdd l a)).language ↔
      w ∈ (grammar rs a).language := by
  constructor
  · intro hw
    have hp := generated_sound _ _ (pair_model rs ss a b (Fin.castAdd l a)) hw
      (terminal_word_path rs ss a b w [])
    simp only [grammar,pairRelation,Fin.addCases_left,wordRelation,List.nil_append] at hp
    obtain ⟨v,hv,he⟩ := hp
    subst v
    exact hv
  · intro hw
    have hr : ∀ r ∈ (grammar rs a).rules,
        mapRule (Fin.castAdd l) r ∈ (grammar (pairRules rs ss) (Fin.castAdd l a)).rules := by
      intro r hr
      change _ ∈ (pairRules rs ss).toFinset
      apply List.mem_toFinset.2
      exact List.mem_append_left _ (List.mem_map.2 ⟨r,List.mem_toFinset.1 hr,rfl⟩)
    simpa only [List.map_cons,List.map_nil,mapSymbol,List.map_map,Function.comp_def] using
      map_derivation (grammar rs a) (grammar (pairRules rs ss) (Fin.castAdd l a)) (Fin.castAdd l) hr hw

theorem pair_right_language (rs : List (Rule t k)) (ss : List (Rule t l))
    (a : Fin k) (b : Fin l) (w : List (Fin t)) :
    w ∈ (grammar (pairRules rs ss) (Fin.natAdd k b)).language ↔
      w ∈ (grammar ss b).language := by
  constructor
  · intro hw
    have hp := generated_sound _ _ (pair_model rs ss a b (Fin.natAdd k b)) hw
      (terminal_word_path rs ss a b w [])
    simp only [grammar,pairRelation,Fin.addCases_right,wordRelation,List.nil_append] at hp
    obtain ⟨v,hv,he⟩ := hp
    subst v
    exact hv
  · intro hw
    have hr : ∀ r ∈ (grammar ss b).rules,
        mapRule (Fin.natAdd k) r ∈ (grammar (pairRules rs ss) (Fin.natAdd k b)).rules := by
      intro r hr
      change _ ∈ (pairRules rs ss).toFinset
      apply List.mem_toFinset.2
      exact List.mem_append_right _ (List.mem_map.2 ⟨r,List.mem_toFinset.1 hr,rfl⟩)
    simpa only [List.map_cons,List.map_nil,mapSymbol,List.map_map,Function.comp_def] using
      map_derivation (grammar ss b) (grammar (pairRules rs ss) (Fin.natAdd k b)) (Fin.natAdd k) hr hw

/-- Arbitrary independent finite grammar descriptions reduce to the admitted
ontology consistency problem, with their original start languages unchanged. -/
theorem pair_consistency_iff (rs : List (Rule t k)) (ss : List (Rule t l))
    (a : Fin k) (b : Fin l) :
    Satisfiable (reduction (pairRules rs ss) (Fin.castAdd l a) (Fin.natAdd k b)) ↔
      ∀ w, ¬ (w ∈ (grammar rs a).language ∧ w ∈ (grammar ss b).language) := by
  rw [consistency_iff_disjoint]
  simp only [LanguagesDisjoint,pair_left_language rs ss a b,pair_right_language rs ss a b]

end ContextCalculus.SROIQ.CFG
#print axioms ContextCalculus.SROIQ.CFG.pair_left_language
#print axioms ContextCalculus.SROIQ.CFG.pair_right_language
#print axioms ContextCalculus.SROIQ.CFG.pair_consistency_iff
