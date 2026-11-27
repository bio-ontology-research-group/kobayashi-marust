import ContextCalculus.SROIQ.AutomatonRankSynthesis
import ContextCalculus.SROIQ.AutomatonClosureObstacle

/-! A semantic role quotient beyond stack ranking.

A cyclic square hierarchy with a reflexive member forces its four relations
to coincide and to be reflexive/transitive. The equivalent replacement uses
one transitive representative and six ordinary inclusions. It preserves the
entire interpretation, hence arbitrary surrounding axioms, without a model
finiteness premise. This module does not cover the original nonreflexive
four-role example or the nonregular six-role example. -/
namespace ContextCalculus.SROIQ.ReflexiveRoleCollapse
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Clause Ontology models satClause)

variable {D CName Role : Type}

/-- The roles need not be distinct, positive, or members of a finite type. -/
def cycle (a b c d : RoleT Role) : Ontology CName Role :=
  [.chain [a,a] b, .chain [c,c] d, .chain [b] c, .chain [d] a, .chain [] a]

def collapsed (a b c d : RoleT Role) : Ontology CName Role :=
  [.chain [] a, .chain [a,a] a,
   .chain [a] b, .chain [b] a, .chain [a] c, .chain [c] a,
   .chain [a] d, .chain [d] a]

private theorem chain_nil (I : Interp D CName Role) (R : RoleT Role) :
    satClause I (.chain [] R) ↔ ∀ x, I.rt R x x := by
  simp [satClause, Interp.path]

private theorem chain_one (I : Interp D CName Role) (R S : RoleT Role) :
    satClause I (.chain [R] S) ↔ ∀ x y, I.rt R x y → I.rt S x y := by
  simp [satClause, Interp.path]

private theorem chain_two (I : Interp D CName Role) (R S T : RoleT Role) :
    satClause I (.chain [R,S] T) ↔
      ∀ x y z, I.rt R x y → I.rt S y z → I.rt T x z := by
  simp only [satClause, Interp.path, exists_eq_right]
  constructor
  · intro h x y z hxy hyz; exact h x z ⟨y,hxy,hyz⟩
  · intro h x z ⟨y,hxy,hyz⟩; exact h x y z hxy hyz

/-- Semantic characterization exposes the equality needed for a quotient,
not just equisatisfiability or preservation of a selected query. -/
def Quotient (I : Interp D CName Role) (a b c d : RoleT Role) : Prop :=
  (∀ x, I.rt a x x) ∧
  (∀ x y z, I.rt a x y → I.rt a y z → I.rt a x z) ∧
  I.rt b = I.rt a ∧ I.rt c = I.rt a ∧ I.rt d = I.rt a

theorem models_cycle_iff (I : Interp D CName Role) (a b c d : RoleT Role) :
    models I (cycle a b c d) ↔ Quotient I a b c d := by
  simp only [models, cycle, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, chain_two, chain_one, chain_nil]
  constructor
  · rintro ⟨hab,hcd,hbc,hda,hrefl⟩
    have ab : ∀ x y, I.rt a x y → I.rt b x y := fun x y h => hab x y y h (hrefl y)
    have ac : ∀ x y, I.rt a x y → I.rt c x y := fun x y h => hbc x y (ab x y h)
    have crefl : ∀ x, I.rt c x x := fun x => ac x x (hrefl x)
    have cd : ∀ x y, I.rt c x y → I.rt d x y := fun x y h => hcd x y y h (crefl y)
    have ca : ∀ x y, I.rt c x y → I.rt a x y := fun x y h => hda x y (cd x y h)
    have ba : ∀ x y, I.rt b x y → I.rt a x y := fun x y h => ca x y (hbc x y h)
    refine ⟨hrefl, fun x y z hxy hyz => ba x z (hab x y z hxy hyz), ?_, ?_, ?_⟩
    · funext x y; exact propext ⟨ba x y, ab x y⟩
    · funext x y; exact propext ⟨ca x y, ac x y⟩
    · funext x y; exact propext ⟨hda x y, fun h => cd x y (ac x y h)⟩
  · rintro ⟨hr,ht,hb,hc,hd⟩
    simp only [hb,hc,hd]
    exact ⟨ht,ht,fun _ _ h => h,fun _ _ h => h,hr⟩

theorem models_collapsed_iff (I : Interp D CName Role) (a b c d : RoleT Role) :
    models I (collapsed a b c d) ↔ Quotient I a b c d := by
  simp only [models, collapsed, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, chain_two, chain_one, chain_nil]
  constructor
  · rintro ⟨hr,ht,hab,hba,hac,hca,had,hda⟩
    refine ⟨hr,ht,?_,?_,?_⟩
    · funext x y; exact propext ⟨hba x y,hab x y⟩
    · funext x y; exact propext ⟨hca x y,hac x y⟩
    · funext x y; exact propext ⟨hda x y,had x y⟩
  · rintro ⟨hr,ht,hb,hc,hd⟩
    simp only [hb,hc,hd]
    exact ⟨hr,ht,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,
      fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

/-- An exact, identity-on-models replacement in any surrounding ontology.
No restriction on counting roles or other clauses is needed for this step. -/
theorem models_replace (I : Interp D CName Role) (a b c d : RoleT Role)
    (before after : Ontology CName Role) :
    models I (before ++ cycle a b c d ++ after) ↔
      models I (before ++ collapsed a b c d ++ after) := by
  simp only [models, List.mem_append, or_imp, forall_and]
  change ((_ ∧ models I (cycle a b c d)) ∧ _) ↔ ((_ ∧ models I (collapsed a b c d)) ∧ _)
  rw [models_cycle_iff, models_collapsed_iff]

section Rewrite
variable [DecidableEq CName] [DecidableEq Role]

/-- All five source axioms must be present; no semantic assumption is guessed. -/
def hasCycleB (O : Ontology CName Role) (a b c d : RoleT Role) : Bool :=
  (cycle a b c d).all fun cl => O.contains cl

/-- Remove the witnessed cycle clauses and install their exact quotient.
Every other clause, including number restrictions, is retained verbatim. -/
def replaceCycle (O : Ontology CName Role) (a b c d : RoleT Role) : Ontology CName Role :=
  O.filter (fun cl => !(cycle a b c d).contains cl) ++ collapsed a b c d

theorem models_replaceCycle_iff (I : Interp D CName Role) (O : Ontology CName Role)
    (a b c d : RoleT Role) (h : hasCycleB O a b c d = true) :
    models I (replaceCycle O a b c d) ↔ models I O := by
  have hsub : ∀ cl ∈ cycle a b c d, cl ∈ O := by
    simpa [hasCycleB, List.all_eq_true] using h
  constructor
  · intro hI cl hcl
    have hnew : models I (collapsed a b c d) :=
      fun x hx => hI x (List.mem_append_right _ hx)
    have hold := (models_cycle_iff I a b c d).2 ((models_collapsed_iff I a b c d).1 hnew)
    by_cases hc : cl ∈ cycle a b c d
    · exact hold cl hc
    · exact hI cl (List.mem_append_left _ (by simp [List.mem_filter, hcl, hc]))
  · intro hI cl hcl
    have hold : models I (cycle a b c d) := fun x hx => hI x (hsub x hx)
    have hnew := (models_collapsed_iff I a b c d).2 ((models_cycle_iff I a b c d).1 hold)
    rcases List.mem_append.1 hcl with hk | hk
    · exact hI cl (List.mem_filter.1 hk).1
    · exact hnew cl hk

/-- Total optional normalization. Missing patterns leave the input unchanged. -/
def collapseIf (O : Ontology CName Role) (a b c d : RoleT Role) : Ontology CName Role :=
  if hasCycleB O a b c d then replaceCycle O a b c d else O

theorem models_collapseIf_iff (I : Interp D CName Role) (O : Ontology CName Role)
    (a b c d : RoleT Role) : models I (collapseIf O a b c d) ↔ models I O := by
  unfold collapseIf
  split_ifs with h
  · exact models_replaceCycle_iff I O a b c d h
  · rfl

/-- All old-name subsumptions are preserved, over arbitrary nonempty domains. -/
theorem entailsSub_collapseIf_iff (O : Ontology CName Role) (a b c d : RoleT Role)
    (X Y : CName) :
    SRIQ.EntailsSub (collapseIf O a b c d) X Y ↔ SRIQ.EntailsSub O X Y := by
  simp only [SRIQ.EntailsSub, models_collapseIf_iff]
end Rewrite

namespace Example
open AutomatonClosureObstacle (a b c d)

def original : Ontology (Fin 1) (Fin 4) := cycle a b c d
def replacement : Ontology (Fin 1) (Fin 4) := collapsed a b c d

theorem original_regular : Proc.regularB original = true := by decide +kernel
theorem original_not_ranked : Ranked.synthesisCheck original = false := by decide +kernel
theorem replacement_regular : Proc.regularB replacement = true := by decide +kernel
theorem replacement_ranked : Ranked.synthesisCheck replacement = true := by decide +kernel

theorem original_no_rank (ranking : RoleT (Fin 4) → Nat) (width : Nat) :
    ¬ Ranked.StackRank original ranking width := by
  intro h
  have hh := Ranked.synthesisCheck_iff.2 ⟨ranking,width,h⟩
  rw [original_not_ranked] at hh
  contradiction

theorem rewrite_computes : collapseIf original a b c d = replacement := by decide +kernel

theorem rewritten_ranked : Ranked.synthesisCheck (collapseIf original a b c d) = true := by
  rw [rewrite_computes]
  exact replacement_ranked

theorem model_equivalence (I : Interp D (Fin 1) (Fin 4)) :
    models I original ↔ models I replacement := by
  rw [original, replacement, models_cycle_iff, models_collapsed_iff]
end Example
end ContextCalculus.SROIQ.ReflexiveRoleCollapse
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.models_cycle_iff
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.models_replace
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.original_not_ranked
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.replacement_ranked
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.model_equivalence

#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.models_collapseIf_iff
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.entailsSub_collapseIf_iff
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.original_no_rank
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.rewrite_computes
#print axioms ContextCalculus.SROIQ.ReflexiveRoleCollapse.Example.rewritten_ranked
