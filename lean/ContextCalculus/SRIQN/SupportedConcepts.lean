import ContextCalculus.SRIQN.Rows
import ContextCalculus.SRIQN.ModelGuidedLoopFree

/-! Unmentioned concept positions can be false in every model. Adding their
negative unit clauses prunes generated types without changing consistency,
nominal names, counting semantics, or selected loop exclusions. -/
namespace ContextCalculus.SRIQN.Support
open ContextCalculus.SRI (Interp RoleT)
variable {n m : Nat} {D : Type}

def baseNames : SRIQ.Clause (Fin n) (Fin m) → List (Fin n)
  | .gci body head => body ++ head
  | .exRight a _ b | .allRight a _ b | .atLeast a _ _ b | .atMost a _ _ b => [a,b]
  | .chain _ _ => []

def names (O : Ontology (Fin n) (Fin m)) : Finset (Fin n) :=
  ((noms O) ++ (basePart O).flatMap baseNames).toFinset

theorem nominal_mem {O : Ontology (Fin n) (Fin m)} {a : Fin n} (h : a ∈ noms O) :
    a ∈ names O := by simp [names,h]

theorem base_mem {O : Ontology (Fin n) (Fin m)} {cl : SRIQ.Clause (Fin n) (Fin m)}
    (h : cl ∈ basePart O) {a : Fin n} (ha : a ∈ baseNames cl) : a ∈ names O := by
  exact List.mem_toFinset.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨cl,h,ha⟩))

def trim (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m)) : Interp D (Fin n) (Fin m) where
  c a x := a ∈ names O ∧ I.c a x
  r := I.r

@[simp] theorem trim_c (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m))
    {a : Fin n} (ha : a ∈ names O) (x : D) : (trim O I).c a x ↔ I.c a x :=
  and_iff_right ha

@[simp] theorem trim_rt (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m))
    (R : RoleT (Fin m)) (x y : D) : (trim O I).rt R x y ↔ I.rt R x y := by
  cases R <;> rfl

@[simp] theorem trim_path (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m)) :
    ∀ (rs : List (RoleT (Fin m))) (x y : D), (trim O I).path rs x y ↔ I.path rs x y
  | [],_,_ => Iff.rfl
  | R::rs,_,_ => by simp only [Interp.path,trim_rt,trim_path O I rs]

theorem sat_base_trim (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m))
    (cl : SRIQ.Clause (Fin n) (Fin m)) (h : ∀ a ∈ baseNames cl, a ∈ names O) :
    SRIQ.satClause (trim O I) cl ↔ SRIQ.satClause I cl := by
  cases cl with
  | gci body head =>
    constructor
    · intro hs x hx
      obtain ⟨a,ha,ha'⟩ := hs x (fun a ha => ⟨h a (List.mem_append_left _ ha),hx a ha⟩)
      exact ⟨a,ha,ha'.2⟩
    · intro hs x hx
      obtain ⟨a,ha,ha'⟩ := hs x (fun a ha => (hx a ha).2)
      exact ⟨a,ha,h a (List.mem_append_right _ ha),ha'⟩
  | exRight a R b =>
    simp only [SRIQ.satClause,trim_c O I (h a (by simp [baseNames])),
      trim_c O I (h b (by simp [baseNames])),trim_rt]
  | allRight a R b =>
    simp only [SRIQ.satClause,trim_c O I (h a (by simp [baseNames])),
      trim_c O I (h b (by simp [baseNames])),trim_rt]
  | atLeast a k R b =>
    simp only [SRIQ.satClause,trim_c O I (h a (by simp [baseNames])),
      trim_c O I (h b (by simp [baseNames])),trim_rt]
  | atMost a k R b =>
    simp only [SRIQ.satClause,trim_c O I (h a (by simp [baseNames])),
      trim_c O I (h b (by simp [baseNames])),trim_rt]
  | chain rs R => simp only [SRIQ.satClause,trim_path,trim_rt]

theorem models_trim {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    (h : models I O) : models (trim O I) O := by
  intro cl hc
  cases cl with
  | base cl => exact (sat_base_trim O I cl (fun _ ha => base_mem (mem_basePart.2 hc) ha)).2 (h _ hc)
  | nom a =>
    obtain ⟨x,hx⟩ := h _ hc
    exact ⟨x,fun y => (trim_c O I (nominal_mem (mem_noms.2 hc)) y).trans (hx y)⟩

def unused (O : Ontology (Fin n) (Fin m)) : List (Fin n) :=
  (List.finRange n).filter fun a => a ∉ names O

def negative (a : Fin n) : Clause (Fin n) (Fin m) := .base (.gci [a] [])

def restrictSupport (O : Ontology (Fin n) (Fin m)) : Ontology (Fin n) (Fin m) :=
  O ++ (unused O).map negative

@[simp] theorem mem_unused (O : Ontology (Fin n) (Fin m)) (a : Fin n) :
    a ∈ unused O ↔ a ∉ names O := by simp [unused]

@[simp] theorem noms_restrictSupport (O : Ontology (Fin n) (Fin m)) :
    noms (restrictSupport O) = noms O := by
  simp [restrictSupport,noms,List.filterMap_append,List.filterMap_map,negative]

theorem basePart_restrictSupport (O : Ontology (Fin n) (Fin m)) :
    basePart (restrictSupport O) = basePart O ++ (unused O).map (fun a => SRIQ.Clause.gci [a] []) := by
  simp [restrictSupport,basePart,List.filterMap_append,List.filterMap_map,negative]

theorem models_restrictSupport {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    (h : models I O) : models (trim O I) (restrictSupport O) := by
  intro cl hc
  rcases List.mem_append.1 hc with hc | hc
  · exact models_trim h _ hc
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hc
    intro x hx
    exact False.elim ((mem_unused O a).1 ha (hx a (by simp)).1)

theorem models_of_restrictSupport {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    (h : models I (restrictSupport O)) : models I O :=
  fun cl hc => h cl (List.mem_append_left _ hc)

/-- Both SAT and UNSAT are preserved over the same domain and role relations. -/
theorem consistent_restrictSupport (O : Ontology (Fin n) (Fin m)) :
    ConsistentN (restrictSupport O) ↔ ConsistentN O := by
  constructor
  · rintro ⟨D,hD,I,hI⟩; exact ⟨D,hD,I,models_of_restrictSupport hI⟩
  · rintro ⟨D,hD,I,hI⟩; exact ⟨D,hD,trim O I,models_restrictSupport hI⟩

theorem loopFree_trim (O : Ontology (Fin n) (Fin m)) (I : Interp D (Fin n) (Fin m))
    (lam : List (RoleT (Fin m))) : LoopFreeOn lam (trim O I) ↔ LoopFreeOn lam I := by
  simp only [LoopFreeOn,trim_rt]

theorem loopFreeConsistent_restrictSupport (O : Ontology (Fin n) (Fin m))
    (lam : List (RoleT (Fin m))) :
    LoopFreeConsistentN (restrictSupport O) lam ↔ LoopFreeConsistentN O lam := by
  constructor
  · rintro ⟨D,hD,I,hI,hL⟩; exact ⟨D,hD,I,models_of_restrictSupport hI,hL⟩
  · rintro ⟨D,hD,I,hI,hL⟩
    exact ⟨D,hD,trim O I,models_restrictSupport hI,(loopFree_trim O I lam).2 hL⟩

private theorem isALCHOIQ_addNegative (O : Ontology (Fin n) (Fin m)) (as : List (Fin n))
    (h : IsALCHOIQ O) : IsALCHOIQ (O ++ as.map negative) := by
  induction as generalizing O with
  | nil => simpa using h
  | cons a as ih =>
    simpa [List.map_cons,List.append_assoc,negative] using ih (O ++ [negative a])
      (isALCHOIQ_append_gci h [a] [])

private theorem isC2a_addNegative (O : Ontology (Fin n) (Fin m)) (as : List (Fin n))
    (h : IsC2a O) : IsC2a (O ++ as.map negative) := by
  induction as generalizing O with
  | nil => simpa using h
  | cons a as ih =>
    simpa [List.map_cons,List.append_assoc,negative] using ih (O ++ [negative a])
      (isC2a_append_bot h [a])

theorem isALCHOIQ_restrictSupport {O : Ontology (Fin n) (Fin m)} (h : IsALCHOIQ O) :
    IsALCHOIQ (restrictSupport O) := isALCHOIQ_addNegative O _ h

theorem isC2a_restrictSupport {O : Ontology (Fin n) (Fin m)} (h : IsC2a O) :
    IsC2a (restrictSupport O) := isC2a_addNegative O _ h

/-- The new closed types are exactly the original closed types on actual support. -/
theorem closed_restrictSupport (O : Ontology (Fin n) (Fin m)) (t : Finset (Fin n)) :
    SRIQ.Closed (basePart (restrictSupport O)) t ↔
      SRIQ.Closed (basePart O) t ∧ t ⊆ names O := by
  rw [SRIQ.closed_iff,SRIQ.closed_iff,basePart_restrictSupport]
  constructor
  · intro h
    refine ⟨fun body head hc ht => h body head (List.mem_append_left _ hc) ht,?_⟩
    intro a ha
    by_contra hn
    have hc : SRIQ.Clause.gci [a] [] ∈ basePart O ++
        (unused O).map (fun a => SRIQ.Clause.gci [a] []) :=
      List.mem_append_right _ (List.mem_map.2 ⟨a,(mem_unused O a).2 hn,rfl⟩)
    obtain ⟨b,hb,_⟩ := h [a] [] hc (by simpa)
    simp at hb
  · rintro ⟨h,ht⟩ body head hc hb
    rcases List.mem_append.1 hc with hc | hc
    · exact h body head hc hb
    · obtain ⟨a,ha,he⟩ := List.mem_map.1 hc
      cases he
      exact False.elim ((mem_unused O a).1 ha (ht (hb a (by simp))))

end ContextCalculus.SRIQN.Support
#print axioms ContextCalculus.SRIQN.Support.consistent_restrictSupport
#print axioms ContextCalculus.SRIQN.Support.loopFreeConsistent_restrictSupport
#print axioms ContextCalculus.SRIQN.Support.isC2a_restrictSupport
#print axioms ContextCalculus.SRIQN.Support.closed_restrictSupport
