import ContextCalculus.SROIQ.StrongRoleCompiler
import ContextCalculus.SROIQ.FiniteAutomatonNumeric

/-! Numeric object-model adapter for the automatic strong-role compiler.
The only admission premises concern the original source: automatic role
compilation and the existing simple counting-role restriction. -/
namespace ContextCalculus.SROIQ.StrongRoleCompiler.Numeric
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Ontology models)
open Proc (RT)
open RoleEquivalenceNormalize (normalize)
variable {n m : Nat} {D : Type}

abbrev kC (O : Ontology (Fin n) (Fin m)) : Nat :=
  FiniteAutomaton.Numeric.extra (normalize O) (compiled O)

def CondC (O : Ontology (Fin n) (Fin m)) : Prop :=
  admittedB O = true ∧ FiniteAutomaton.SimpleCounts O

def encChain (O : Ontology (Fin n) (Fin m)) : Ontology (Fin (n + kC O)) (Fin m) :=
  FiniteAutomaton.Numeric.encode (normalize O) (compiled O)

def upC (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m)) :
    Interp D (Fin (n + kC O)) (Fin m) :=
  FiniteAutomaton.Numeric.up (normalize O) (compiled O) I

def downC (O : Ontology (Fin n) (Fin m)) (J : Interp D (Fin (n + kC O)) (Fin m)) :
    Interp D (Fin n) (Fin m) :=
  FiniteAutomaton.Numeric.down (normalize O) (compiled O) J

theorem encChain_isALCHIQ (O : Ontology (Fin n) (Fin m)) : SRIQ.IsALCHIQ (encChain O) :=
  FiniteAutomaton.Numeric.encode_shape _ _

theorem models_upC {O : Ontology (Fin n) (Fin m)} (h : CondC O)
    {I : Interp D (Fin n) (Fin m)} (hI : models I O) : models (upC O I) (encChain O) :=
  FiniteAutomaton.Numeric.models_up (ListedRoleAutomaton.compiled_certificate h.1)
    ((RoleEquivalenceNormalize.models_normalize_iff I O).2 hI)

theorem models_downC {O : Ontology (Fin n) (Fin m)} (h : CondC O)
    {J : Interp D (Fin (n + kC O)) (Fin m)} (hJ : models J (encChain O)) : models (downC O J) O :=
  (RoleEquivalenceNormalize.models_normalize_iff _ O).1
    (FiniteAutomaton.Numeric.models_down (ListedRoleAutomaton.compiled_certificate h.1)
      (RoleEquivalenceNormalize.simpleCounts_normalize h.2) hJ)

theorem upC_old {O : Ontology (Fin n) (Fin m)}
    (I : Interp D (Fin n) (Fin m)) (a : Fin n) (x : D) :
    (upC O I).c (Fin.castAdd _ a) x ↔ I.c a x := FiniteAutomaton.Numeric.up_old _ _ I a x

theorem downC_old {O : Ontology (Fin n) (Fin m)}
    (J : Interp D (Fin (n + kC O)) (Fin m)) (a : Fin n) (x : D) :
    (downC O J).c a x ↔ J.c (Fin.castAdd _ a) x := Iff.rfl

theorem upC_rt {O : Ontology (Fin n) (Fin m)} (I : Interp D (Fin n) (Fin m)) (R : RT m) :
    (upC O I).rt R = I.rt R := FiniteAutomaton.Numeric.up_rt _ _ I R

theorem downC_rt {O : Ontology (Fin n) (Fin m)}
    {J : Interp D (Fin (n + kC O)) (Fin m)} (R : RT m) (x y : D) :
    (downC O J).rt R x y ↔ ∃ w, Gen O w R ∧ J.path w x y := by
  unfold downC
  rw [FiniteAutomaton.Numeric.down_rt]
  simp only [RoleEquivalenceNormalize.gen_normalize_iff]

theorem downC_rt_simple {O : Ontology (Fin n) (Fin m)}
    {J : Interp D (Fin (n + kC O)) (Fin m)} (hJ : models J (encChain O))
    {R : RT m} (hs : SimpleC O R) (x y : D) :
    (downC O J).rt R x y ↔ J.rt R x y :=
  FiniteAutomaton.Numeric.down_rt_simple hJ
    ((RoleEquivalenceNormalize.simple_normalize_iff O R).2 hs) x y
end ContextCalculus.SROIQ.StrongRoleCompiler.Numeric
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Numeric.encChain_isALCHIQ
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Numeric.models_upC
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Numeric.models_downC
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Numeric.downC_rt_simple
