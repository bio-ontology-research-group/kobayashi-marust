import ContextCalculus.SROIQ.CFGSourceAdmission
import ContextCalculus.OWL.Parse

/-! Kernel-checked controls for overlap, disjointness, epsilon and unit rules;
no finite ontology search is used as evidence for the semantic equivalence. -/
namespace ContextCalculus.SROIQ.CFG.Tests

def literalRules {t : Nat} (a : Fin t) : List (Rule t 1) :=
  [⟨0,[.terminal a]⟩]

def literalRelation {t : Nat} (a : Fin t) : Symbol (Fin t) (Fin 1) → List (Fin t) → List (Fin t) → Prop
  | .terminal b,x,y => y = x ++ [b]
  | .nonterminal _,x,y => y = x ++ [a]

theorem literal_model {t : Nat} (a : Fin t) :
    GrammarModel (grammar (literalRules a) 0) (literalRelation a) := by
  intro r hr x y hp
  change Rule t 1 at r
  have hr' : r = ⟨0,[.terminal a]⟩ := by
    change r ∈ ([⟨0,[.terminal a]⟩] : List (Rule t 1)).toFinset at hr
    exact List.mem_singleton.1 (List.mem_toFinset.1 hr)
  subst r
  obtain ⟨z,hxz,hzy⟩ := hp
  exact hzy ▸ hxz

theorem literal_language {t : Nat} (a : Fin t) (w : List (Fin t)) :
    w ∈ (grammar (literalRules a) 0).language ↔ w = [a] := by
  constructor
  · intro hw
    have hp : paths (literalRelation a) (w.map Symbol.terminal) [] w := by
      clear hw
      suffices ∀ x, paths (literalRelation a) (w.map Symbol.terminal) x (x ++ w) by
        simpa using this []
      induction w with
      | nil => intro x; simp [paths]
      | cons b w ih =>
        intro x
        exact ⟨x ++ [b],rfl,by simpa [List.append_assoc] using ih (x ++ [b])⟩
    exact generated_sound _ _ (literal_model a) hw hp
  · rintro rfl
    exact ContextFreeGrammar.Produces.single ⟨(⟨0,[.terminal a]⟩ : Rule t 1),
      by change _ ∈ (literalRules a).toFinset; simp [literalRules],.input_output⟩

def same : SRIQ.Ontology (Fin 4) (Fin (roleCount 2 2)) :=
  reduction (pairRules (literalRules (0 : Fin 2)) (literalRules (0 : Fin 2))) 0 1

def separate : SRIQ.Ontology (Fin 4) (Fin (roleCount 2 2)) :=
  reduction (pairRules (literalRules (0 : Fin 2)) (literalRules (1 : Fin 2))) 0 1

theorem same_unsatisfiable : ¬ Satisfiable same := by
  intro h
  have hd := (pair_consistency_iff (literalRules (0 : Fin 2)) (literalRules (0 : Fin 2)) 0 0).1 h
  exact hd [0] ⟨(literal_language 0 [0]).2 rfl,(literal_language 0 [0]).2 rfl⟩

theorem separate_satisfiable : Satisfiable separate := by
  apply (pair_consistency_iff (literalRules (0 : Fin 2)) (literalRules (1 : Fin 2)) 0 0).2
  intro w ⟨h0,h1⟩
  have he := ((literal_language 0 w).1 h0).symm.trans ((literal_language 1 w).1 h1)
  cases he

/-- Two unit productions and an epsilon production, requiring no CNF conversion. -/
def epsilonUnit : List (Rule 1 3) :=
  [⟨0,[.nonterminal 1]⟩,⟨1,[.nonterminal 2]⟩,⟨2,[]⟩]

theorem epsilonUnit_generates : [] ∈ (grammar epsilonUnit 0).language := by
  have h01 : (grammar epsilonUnit 0).Produces [.nonterminal (0 : Fin 3)] [.nonterminal (1 : Fin 3)] :=
    ⟨(⟨0,[.nonterminal (1 : Fin 3)]⟩ : Rule 1 3),by change _ ∈ epsilonUnit.toFinset; simp [epsilonUnit],.input_output⟩
  have h12 : (grammar epsilonUnit 0).Produces [.nonterminal (1 : Fin 3)] [.nonterminal (2 : Fin 3)] :=
    ⟨(⟨1,[.nonterminal (2 : Fin 3)]⟩ : Rule 1 3),by change _ ∈ epsilonUnit.toFinset; simp [epsilonUnit],.input_output⟩
  have h2 : (grammar epsilonUnit 0).Produces [.nonterminal (2 : Fin 3)] [] :=
    ⟨(⟨2,[]⟩ : Rule 1 3),by change _ ∈ epsilonUnit.toFinset; simp [epsilonUnit],.input_output⟩
  exact h01.single.trans (h12.single.trans h2.single)

/-- Genuine nonlinear recursive CFG production, not a one-sided automaton case. -/
def recursiveRules : List (Rule 2 1) :=
  [⟨0,[.terminal 0,.nonterminal 0,.nonterminal 0,.terminal 1]⟩,⟨0,[]⟩]

#guard Proc.regularB same
#guard Proc.regularB separate
#guard Proc.regularB (roleOntology (n := 1) epsilonUnit)
#guard Proc.regularB (roleOntology (n := 1) recursiveRules)
#guard (Source.ontology same).isSROIQDKB
#guard (Source.ontology separate).isSROIQDKB
#guard (Source.ontology (roleOntology (n := 1) epsilonUnit)).isSROIQDKB
#guard (Source.ontology (roleOntology (n := 1) recursiveRules)).isSROIQDKB
#guard (Source.ontology same).axioms.length == same.length
#guard Source.clsName (0 : Fin 4) != Source.roleName (0 : Fin 4)

def parsedControl : Except String OWL.Ontology := OWL.parse
  "Ontology(Declaration(Class(<urn:cfg:C>)) Declaration(ObjectProperty(<urn:cfg:E>)) ReflexiveObjectProperty(<urn:cfg:E>) SubClassOf(owl:Thing ObjectSomeValuesFrom(<urn:cfg:E> <urn:cfg:C>)))"

#guard match parsedControl with | .ok O => O.isSROIQDKB | .error _ => false

/-- Actual existing frontend normalization, stopping before automaton search. -/
def normalizedRegular (O : OWL.Ontology) : Bool :=
  match OWLFrontend.translateSHOIQD (OWLFrontend.roleOff O) [] with
  | none => false
  | some T => match OWLFrontend.roleCls T O with
    | none => false
    | some E => Proc.regularB (SRIQD.objPart (SRIQN.dbase
        (OWLFrontend.dosnC T (OWLFrontend.SHOIQ.nomNames (OWLFrontend.roleOff O) []) E)))

#guard normalizedRegular (Source.declaredOntology same)
#guard normalizedRegular (Source.declaredOntology separate)
#guard normalizedRegular (Source.declaredOntology (roleOntology (n := 1) epsilonUnit))
#guard normalizedRegular (Source.declaredOntology (roleOntology (n := 1) recursiveRules))
#guard (Source.declaredOntology same).isSROIQDKB
#guard (Source.declaredOntology separate).isSROIQDKB

end ContextCalculus.SROIQ.CFG.Tests
#print axioms ContextCalculus.SROIQ.CFG.Tests.same_unsatisfiable
#print axioms ContextCalculus.SROIQ.CFG.Tests.separate_satisfiable
#print axioms ContextCalculus.SROIQ.CFG.Tests.epsilonUnit_generates
