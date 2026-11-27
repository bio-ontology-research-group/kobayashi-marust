import ContextCalculus.SRIQN.NominalFamilySearch

namespace ContextCalculus.SRIQN.Proc
private def B : SRIQ.Ontology (Fin 3) (Fin 0) := []

-- Empty cores are allowed only when no nominal remains, including false callbacks.
#guard nominalFamilyAny B {0,1} 0 ∅ (fun _ => true)
#guard !nominalFamilyAny B {0,1} 0 {0} (fun _ => true)
#guard !nominalFamilyAny B {0,1} 0 ∅ (fun _ => false)
-- Final placement is forced, and already assigned names cannot reappear.
#guard nominalFamilyAny B {0,1} 1 {0,1} (fun ty => decide (0 ∈ ty 0 ∧ 1 ∈ ty 0))
#guard !nominalFamilyAny B {0,1} 1 {0,1} (fun ty => decide (0 ∉ ty 0))
#guard !nominalFamilyAny B {0,1} 1 {1} (fun ty => decide (0 ∈ ty 0))
#guard nominalFamilyAny B {0,1} 1 {1} (fun ty => decide (0 ∉ ty 0 ∧ 1 ∈ ty 0))
-- Both owner permutations and merged ownership are retained by the general family.
#guard nominalFamilyAny B {0,1} 2 {0,1} (fun ty => decide (0 ∈ ty 0 ∧ 1 ∈ ty 1))
#guard nominalFamilyAny B {0,1} 2 {0,1} (fun ty => decide (1 ∈ ty 0 ∧ 0 ∈ ty 1))
#guard nominalFamilyAny B {0,1} 2 {0,1} (fun ty => decide (0 ∈ ty 0 ∧ 1 ∈ ty 0))
#guard !nominalFamilyAny B {0,1} 2 {0,1} (fun ty => decide (0 ∈ ty 0 ∧ 0 ∈ ty 1))
-- C2a coverage separately rejects an unnamed extra core; no-nominal behavior stays general.
#guard !funsOwnedNominalAny B [0] 2 (fun _ => true)
#guard funsOwnedNominalAny B [] 1 (fun ty => decide (2 ∈ ty 0))
#guard !funsOwnedNominalAny ([.gci [0] []] : SRIQ.Ontology (Fin 3) (Fin 0)) [0] 1 (fun _ => true)
#guard typesBetweenAny B {0} {0,1} (fun t => decide (0 ∈ t ∧ 1 ∈ t ∧ 2 ∉ t))
#guard !typesBetweenAny B {0} {0,1} (fun t => decide (2 ∈ t))
end ContextCalculus.SRIQN.Proc
