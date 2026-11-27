import ContextCalculus.SRIQD.ABoxProcedure

/-! Datatype requirements depend only on their subject concepts. Enumerate
those projected patterns, not the powerset of all object concepts. Satisfaction is
downward closed, so failure is upward closed: each forbidden positive
conjunction implies bottom. -/
namespace ContextCalculus.SRIQD.Proc.DataProjection
open ContextCalculus.SRI (Interp)
variable {n m p q : Nat}

abbrev DOnt (n m p q : Nat) := Ontology (Fin n) (Fin m) (Fin p) (Fin q)

def subject : Clause (Fin n) (Fin m) (Fin p) (Fin q) → Option (Fin n)
  | .dEx a .. | .dAll a .. | .dAtLeast a .. | .dAtMost a .. => some a
  | _ => none

def names (O : DOnt n m p q) : List (Fin n) := (O.filterMap subject).eraseDups

def subjects (O : DOnt n m p q) : Finset (Fin n) := (names O).toFinset

theorem subject_mem {O : DOnt n m p q} {cl : Clause (Fin n) (Fin m) (Fin p) (Fin q)}
    (hc : cl ∈ O) {a : Fin n} (ha : subject cl = some a) : a ∈ subjects O := by
  simp only [subjects,names,List.mem_toFinset,List.mem_eraseDups]
  exact List.mem_filterMap.2 ⟨cl,hc,ha⟩

theorem dataSat_mono (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat)
    {t u : Finset (Fin n)} (hsub : t ⊆ u) : DataSat O card u → DataSat O card t := by
  rintro ⟨Dn,h⟩
  refine ⟨Dn,⟨h.up,h.card,?_,?_,?_,?_⟩⟩
  · intro a r head hc ha; exact h.all a r head hc (hsub ha)
  · intro a r pos neg hc ha; exact h.ex a r pos neg hc (hsub ha)
  · intro a k r pos neg hc ha; exact h.atLeast a k r pos neg hc (hsub ha)
  · intro a k r pos neg hc ha; exact h.atMost a k r pos neg hc (hsub ha)

theorem dataSat_projection (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat)
    (t : Finset (Fin n)) : DataSat O card (t ∩ subjects O) ↔ DataSat O card t := by
  constructor
  · rintro ⟨Dn,h⟩
    refine ⟨Dn,⟨h.up,h.card,?_,?_,?_,?_⟩⟩
    · intro a r head hc ha
      exact h.all a r head hc (Finset.mem_inter.2 ⟨ha,subject_mem hc rfl⟩)
    · intro a r pos neg hc ha
      exact h.ex a r pos neg hc (Finset.mem_inter.2 ⟨ha,subject_mem hc rfl⟩)
    · intro a k r pos neg hc ha
      exact h.atLeast a k r pos neg hc (Finset.mem_inter.2 ⟨ha,subject_mem hc rfl⟩)
    · intro a k r pos neg hc ha
      exact h.atMost a k r pos neg hc (Finset.mem_inter.2 ⟨ha,subject_mem hc rfl⟩)
  · exact dataSat_mono O card Finset.inter_subset_left

def patterns (O : DOnt n m p q) : List (Finset (Fin n)) :=
  (names O).sublists.map List.toFinset

theorem mem_patterns (O : DOnt n m p q) (t : Finset (Fin n)) :
    t ∈ patterns O ↔ t ⊆ subjects O := by
  constructor
  · intro ht
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.1 ht
    intro a ha
    exact List.mem_toFinset.2 ((List.mem_sublists.1 hxs).subset (List.mem_toFinset.1 ha))
  · intro ht
    refine List.mem_map.2 ⟨(names O).filter (· ∈ t),List.mem_sublists.2 List.filter_sublist,?_⟩
    ext a
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun ha => ⟨List.mem_toFinset.1 (ht ha),ha⟩⟩

def bad (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat) : List (Finset (Fin n)) :=
  (patterns O).filter fun t => !dataSatB O card t

theorem mem_bad (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat) (t : Finset (Fin n)) :
    t ∈ bad O card ↔ t ⊆ subjects O ∧ ¬ DataSat O card t := by
  simp [bad,mem_patterns,← dataSatB_iff]

def forbids (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat) :
    SRIQ.Ontology (Fin n) (Fin m) :=
  (bad O card).map fun t => .gci (toLFin t) []

theorem models_forbids_iff {D : Type} (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat)
    (I : Interp D (Fin n) (Fin m)) :
    SRIQ.models I (forbids O card) ↔ ∀ x, DataSat O card (SRIQ.typeOf I x) := by
  simp only [SRIQ.models,forbids,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,SRIQ.satClause]
  constructor
  · intro h x
    by_contra hn
    have hp : ¬ DataSat O card (SRIQ.typeOf I x ∩ subjects O) :=
      fun hp => hn ((dataSat_projection O card _).1 hp)
    have hm := (mem_bad O card _).2 ⟨Finset.inter_subset_right,hp⟩
    obtain ⟨a,ha,_⟩ := h _ hm x (fun a ha => (SRIQ.mem_typeOf I).1
      (Finset.mem_inter.1 ((mem_toLFin _ _).1 ha)).1)
    simp at ha
  · intro h t ht x hb
    have hsub : t ⊆ SRIQ.typeOf I x := fun a ha => (SRIQ.mem_typeOf I).2
      (hb a ((mem_toLFin _ _).2 ha))
    exact False.elim (((mem_bad O card t).1 ht).2 (dataSat_mono O card hsub (h x)))

def reduce (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat) :
    SRIQ.Ontology (Fin n) (Fin m) := objPart O ++ forbids O card

theorem models_reduce_iff {D : Type} (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat)
    (I : Interp D (Fin n) (Fin m)) :
    SRIQ.models I (reduce O card) ↔
      SRIQ.models I (objPart O) ∧ ∀ x, DataSat O card (SRIQ.typeOf I x) := by
  rw [reduce,models_append,models_forbids_iff]

theorem models_reduce_eq_old {D : Type} (O : DOnt n m p q) (card : Finset (Fin q) → Option Nat)
    (I : Interp D (Fin n) (Fin m)) :
    SRIQ.models I (reduce O card) ↔ SRIQ.models I (reduceQ O card) := by
  rw [models_reduce_iff,reduceQ,models_reduceWith_iff mem_toLFin mem_badQ]

theorem isALCHIQ_reduce {O : DOnt n m p q} (hA : IsALCHIQ O) (card : Finset (Fin q) → Option Nat) :
    SRIQ.IsALCHIQ (reduce O card) := by
  intro body S hcl
  rcases List.mem_append.1 hcl with h | h
  · exact hA body S h
  · obtain ⟨t,_,he⟩ := List.mem_map.1 h
    cases he

end ContextCalculus.SRIQD.Proc.DataProjection
#print axioms ContextCalculus.SRIQD.Proc.DataProjection.dataSat_projection
#print axioms ContextCalculus.SRIQD.Proc.DataProjection.models_reduce_eq_old
